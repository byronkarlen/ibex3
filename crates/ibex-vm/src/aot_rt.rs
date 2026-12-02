//! AOT module registration, content-hash verification, and standalone `ibex_aot_main` runtime entry.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — AOT module hash verification & standalone entry

use crate::abi::{IBEX_AOT_ABI_VERSION, IbexAotFn};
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
                .module
                .as_ref()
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
        let m = self.module.as_mut().unwrap();
        for (idx, &f) in fns.iter().enumerate() {
            m.funcs[idx].aot_fn = f;
        }
        Ok(())
    }

    /// Execute the entry function of an already-loaded module (with optional AOT functions bound)
    /// using resumable fuel stepping.
    pub fn run_loaded_module_stepped(&mut self) -> Result<RunOutcome, VmError> {
        let entry_fn = self
            .module
            .as_ref()
            .ok_or_else(|| VmError::Internal("no module loaded".into()))?
            .entry_func;
        let code_ptr = self.ensure_verified(entry_fn)?;
        let cl_ptr = self
            .alloc_gc(ibex_heap::closure_size(0))
            .map_err(|_| VmError::OutOfMemory)?;
        unsafe {
            let cl = self.heap.ptr_to_raw(cl_ptr) as *mut ClosureCell;
            (*cl).header = CellHeader::new(CellKind::Closure, 0, 0, entry_fn);
            (*cl).proto = self.roots.intrinsics.function_proto;
            (*cl).instance_shape = 0;
            (*cl).props = HeapPtr32::NULL;
            (*cl).module_id = 0;
        }
        let closure_val = Value::from_object(cl_ptr);
        let this_val = Value::from_object(self.roots.intrinsics.global_obj);
        match self.enter_closure_inner(entry_fn, code_ptr, closure_val, this_val, &[], true)? {
            RunOutcome::OutOfFuel => Ok(RunOutcome::OutOfFuel),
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

/// Standalone C-ABI entry point linked into AOT-compiled native binaries.
/// Supports `--print-result`, `--print-fuel`, `--fuel <N>`, `--no-lockdown`, `--stats` CLI flags.
#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_aot_main(
    ibc_ptr: *const u8,
    ibc_len: usize,
    expected_hash: u64,
    abi_version: u32,
    fns_ptr: *const Option<IbexAotFn>,
    num_fns: usize,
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

    let args: Vec<String> = std::env::args().skip(1).collect();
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
            "--fuel" if i + 1 < args.len() => {
                i += 1;
                if let Ok(f) = args[i].parse::<u64>() {
                    cfg.fuel_budget = f;
                }
            }
            "--step-fuel" if i + 1 < args.len() => {
                i += 1;
                if let Ok(f) = args[i].parse::<u64>() {
                    step_fuel = Some(f);
                    cfg.fuel_budget = f;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let mut vm = match Vm::new(cfg) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ibex3-aot: failed to initialize VM: {e}");
            return 1;
        }
    };

    let run_res = if let Some(slice) = step_fuel {
        let mut pauses = 0u64;
        let res = (|| -> Result<Value, VmError> {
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
        if print_fuel {
            eprintln!("pauses={pauses}");
        }
        res
    } else {
        vm.run_aot_module(ibc_bytes, expected_hash, abi_version, fns)
    };

    match run_res {
        Ok(val) => {
            if print_result {
                println!("{}", vm.format_value(val));
            }
            if print_fuel {
                eprintln!("fuel_spent={}", vm.fuel_spent());
            }
            if print_stats {
                eprintln!(
                    "stats: minor_gcs={} major_gcs={} slow_get={} slow_put={} slow_new_obj={} slow_call={} slow_budget={}",
                    vm.heap.minor_gcs,
                    vm.heap.major_gcs,
                    vm.slow_get_by_id_cnt,
                    vm.slow_put_by_id_cnt,
                    vm.slow_new_obj_cnt,
                    vm.slow_call_cnt,
                    vm.slow_budget_cnt
                );
            }
            0
        }
        Err(e) => {
            eprintln!("ibex3-aot: {e}");
            1
        }
    }
}
