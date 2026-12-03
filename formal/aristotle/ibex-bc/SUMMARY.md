# Harmonic Aristotle Audit: `ibex3-bc-verifier-v3`

- **Run ID:** `760412e1-69d7-4316-ad3c-6a3a94cd54ab` (sub-run `a6ca047b-aff0-42b4-8d5b-9e3737c2ad45`)
- **Target:** `crates/ibex-bc/src/{verify.rs,format.rs,opcode.rs}` (compiled x86-64 release binary, overflow checks off)
- **Status:** Complete — **6/6 core safety properties PROVED**, **3 counterexamples REFUTED** (all 3 fixed & regression-tested on `main` in commit `9887d51`).

## Formally Proved Properties (6/6)

For any `.ibc` byte buffer where `verify_module_header(bytes)` returns `Ok(view)` and `verify_function(&view, func_id)` returns `Ok(())`:

1. **`verify_function.instructions_in_bounds` (`PROVED`):** Decoding sequentially from PC `0`, every opcode byte is accepted by `Opcode::from_u8` and `pc .. pc + byte_len` lies strictly inside the function's code slice.
2. **`verify_function.jump_targets_boundaries` (`PROVED`):** Every branch target `pc + rel` is non-negative, `< code.len()`, and lands on the start of a decoded instruction.
3. **`verify_function.exception_handler_pc` (`PROVED`):** Every handler exists, `try_start` and `handler_pc` are valid instruction boundaries, `try_start < try_end <= code.len()`, and `exc_reg < num_regs`.
4. **`verify_function.registers_in_bounds` (`PROVED`):** Every register operand — including full `Call`/`Construct`/`CallBuiltin` argument windows and handler `exc_reg` — is `< num_regs`.
5. **`verify_function.indices_in_bounds` (`PROVED`):** Every constant, string, IC, object/array template, function, and `GetUpval` upvalue index operand is in bounds.
6. **`verify_function.no_fall_off_end` (`PROVED`):** The function code is non-empty and the instruction ending exactly at `code.len()` is a control-flow terminator (`Ret`, `RetUndef`, `Throw`, `Jmp`, or `Jmp32`).

## Refuted Counterexamples (All Fixed in `9887d51`)

1. **`verify_function.code_within_code_section` (`REFUTED` -> Fixed in `9887d51`):** `ModuleView::function_code` previously checked `self.bytes.get(start..end)` without clamping `meta.code_off + meta.code_len <= header.code_len`. Now rejected (`"func.code"`).
2. **`verify_function.exception_handler_try_end_boundary` (`REFUTED` -> Fixed in `9887d51`):** Pass 3 previously checked `is_boundary[try_start]` and `is_boundary[handler_pc]` without checking `(e < code.len() && !is_boundary[e])`. Now rejected (`"func.exc"`).
3. **`verify_function.name_str_in_bounds` (`REFUTED` -> Fixed in `9887d51`):** `verify_function` previously omitted `meta.name_str < header.num_strings`. Now rejected (`"func.name_str"`).

## Note on Aristotle's Open Question

Aristotle audited a snapshot prior to the Pass 4 typed heap-operand verifier (`verify_heap_operands`) and flagged `SetClosureUpval` `ins[2]` as unchecked in Passes 1–3. On `main`, Pass 4 (`verify_heap_operands` in `crates/ibex-bc/src/verify.rs`) explicitly validates `SetClosureUpval` upvalue indices against the target closure's `num_upvalues`, `PutOwnBySlot` slot indices, and cell operand types.

*(Like the other archived Aristotle runs, this is a point-in-time x86-64 release-binary audit with explicit stdlib assumptions — see `formal/aristotle/README.md`.)*
