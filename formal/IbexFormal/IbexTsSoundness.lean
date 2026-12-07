/-
  Machine-checked Lean 4 soundness proofs for Ibex TS abstract `TypedIR` certificates
  (`LLP 0020` Phase 3 & `LLP 0020.001` Stage 2):
    1. `bounds_eliminated_lt_sound` / `bounds_eliminated_le_sound`:
       hoisted pre-loop guard implies every loop iteration index is strictly in `0..buf_len`.
    2. `no_alloc_fixed_point_sound`:
       transitive call-graph closure soundness (`may_alloc f = false` implies every reachable
       callee has `direct_alloc = false`).
    3. `entry_exclusivity_disjoint_bytes` & `entry_exclusivity_elements_disjoint`:
       entry byte-range exclusivity check rules out byte overlap across same-type and
       mixed-type (`Float64Array` / `Uint32Array`) buffer views, justifying C11 `restrict`
       and eliminating strict-aliasing (TBAA) UB.
    4. `slab_at_field_in_bounds`:
       validated `IBSL` v1 `SlabView` field offset loads stay within `row_count * stride`.

  Zero `sorry`, zero custom axioms.

  @ref LLP 0020.001#stage-2--conditional-post-gate-checkpoint — TypedIR Lean 4 proofs
-/

namespace IbexFormal.IbexTs

/-- Theorem 1a: For any counted `for (iv = init; iv < lim; iv += step)` loop with
    `init ≥ 0`, `step > 0`, and hoisted pre-loop guard `lim ≤ buf_len`,
    every iteration `k` satisfying the loop guard accesses an in-bounds index `0 ≤ iv < buf_len`. -/
theorem bounds_eliminated_lt_sound
    (init lim step buf_len : Int) (k : Nat)
    (h_init : 0 ≤ init)
    (h_step : 0 < step)
    (h_guard : lim ≤ buf_len)
    (h_cond : init + (k : Int) * step < lim) :
    0 ≤ init + (k : Int) * step ∧ init + (k : Int) * step < buf_len := by
  have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hprod : 0 ≤ (k : Int) * step := Int.mul_nonneg hk (Int.le_of_lt h_step)
  exact ⟨by omega, by omega⟩

/-- Theorem 1b: Inclusive counted loop `for (iv = init; iv ≤ lim; iv += step)` with
    hoisted pre-loop guard `lim + 1 ≤ buf_len` implies `0 ≤ iv < buf_len`. -/
theorem bounds_eliminated_le_sound
    (init lim step buf_len : Int) (k : Nat)
    (h_init : 0 ≤ init)
    (h_step : 0 < step)
    (h_guard : lim + 1 ≤ buf_len)
    (h_cond : init + (k : Int) * step ≤ lim) :
    0 ≤ init + (k : Int) * step ∧ init + (k : Int) * step < buf_len := by
  have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hprod : 0 ≤ (k : Int) * step := Int.mul_nonneg hk (Int.le_of_lt h_step)
  exact ⟨by omega, by omega⟩

/-- Call-graph reachability relation over a finite module of `n` functions. -/
inductive Reachable {n : Nat} (callees : Fin n → List (Fin n)) : Fin n → Fin n → Prop where
  | refl (f : Fin n) : Reachable callees f f
  | step {f g h : Fin n} : g ∈ callees f → Reachable callees g h → Reachable callees f h

/-- A `may_alloc` assignment is a valid fixed point of `certify.rs` Step 1 iff it contains
    every direct allocator and is closed backwards along direct call edges. -/
def ValidAllocFixedPoint {n : Nat}
    (direct_alloc : Fin n → Bool)
    (callees : Fin n → List (Fin n))
    (may_alloc : Fin n → Bool) : Prop :=
  (∀ f, direct_alloc f = true → may_alloc f = true) ∧
  (∀ f g, g ∈ callees f → may_alloc g = true → may_alloc f = true)

/-- Helper: if `may_alloc f = false` at a valid fixed point, every reachable callee also has
    `may_alloc h = false`. -/
theorem no_alloc_propagates {n : Nat}
    {direct_alloc : Fin n → Bool}
    {callees : Fin n → List (Fin n)}
    {may_alloc : Fin n → Bool}
    (hfp : ValidAllocFixedPoint direct_alloc callees may_alloc)
    {f h : Fin n} (hreach : Reachable callees f h)
    (hno : may_alloc f = false) :
    may_alloc h = false := by
  induction hreach with
  | refl => exact hno
  | step hmem _ ih =>
    apply ih
    cases hmg : may_alloc _ with
    | false => rfl
    | true =>
      have hmf := hfp.2 _ _ hmem hmg
      rw [hno] at hmf
      contradiction

/-- Theorem 2: Transitive `no-alloc` call-graph closure soundness (`certify.rs` Step 1).
    If an exported kernel `f` satisfies `may_alloc f = false` at a valid fixed point,
    then NO function `h` reachable from `f` along any call chain directly allocates. -/
theorem no_alloc_fixed_point_sound {n : Nat}
    (direct_alloc : Fin n → Bool)
    (callees : Fin n → List (Fin n))
    (may_alloc : Fin n → Bool)
    (hfp : ValidAllocFixedPoint direct_alloc callees may_alloc)
    (f h : Fin n)
    (hreach : Reachable callees f h)
    (hno : may_alloc f = false) :
    direct_alloc h = false := by
  have hmh := no_alloc_propagates hfp hreach hno
  cases hdh : direct_alloc h with
  | false => rfl
  | true =>
    have hmt := hfp.1 h hdh
    rw [hmh] at hmt
    contradiction

/-- Byte range `[start, stop)` of a live buffer view (TypedArray, BytesView, or SlabView). -/
structure ByteRange where
  start : Nat
  stop  : Nat
  valid : start ≤ stop

/-- The entry-time `&mut` exclusivity guard emitted identically by `emit_c.rs` and `emit_js.rs`
    (LLP 0020.001 §2.2): traps whenever `a.start < b.stop ∧ b.start < a.stop`. -/
def ExclusivityHolds (a b : ByteRange) : Prop :=
  ¬(a.start < b.stop ∧ b.start < a.stop)

/-- Theorem 3a: Entry exclusivity implies complete byte-level disjointness. -/
theorem entry_exclusivity_disjoint_bytes
    (a b : ByteRange)
    (hexcl : ExclusivityHolds a b)
    (addr : Nat)
    (ha : a.start ≤ addr ∧ addr < a.stop) :
    ¬(b.start ≤ addr ∧ addr < b.stop) := by
  intro hb
  apply hexcl
  exact ⟨by omega, by omega⟩

/-- Theorem 3b: Any in-bounds element access in buffer `a` (element size `ea`) and any in-bounds
    element access in buffer `b` (element size `eb`, even with a different C type such as `double`
    vs `uint32_t`) share ZERO byte addresses when entry exclusivity holds. -/
theorem entry_exclusivity_elements_disjoint
    (a b : ByteRange)
    (len_a len_b elem_a elem_b i j off_a off_b : Nat)
    (hexcl : ExclusivityHolds a b)
    (ha_end : a.start + len_a * elem_a ≤ a.stop)
    (hb_end : b.start + len_b * elem_b ≤ b.stop)
    (hi : i < len_a) (hj : j < len_b)
    (hoa : off_a < elem_a) (hob : off_b < elem_b) :
    a.start + i * elem_a + off_a ≠ b.start + j * elem_b + off_b := by
  have hi1 : (i + 1) * elem_a ≤ len_a * elem_a := Nat.mul_le_mul_right elem_a hi
  have hj1 : (j + 1) * elem_b ≤ len_b * elem_b := Nat.mul_le_mul_right elem_b hj
  have h1 : i * elem_a + off_a < len_a * elem_a := by
    have : (i + 1) * elem_a = i * elem_a + elem_a := Nat.succ_mul i elem_a
    omega
  have h2 : j * elem_b + off_b < len_b * elem_b := by
    have : (j + 1) * elem_b = j * elem_b + elem_b := Nat.succ_mul j elem_b
    omega
  intro heq
  have ha_in : a.start ≤ a.start + i * elem_a + off_a ∧ a.start + i * elem_a + off_a < a.stop := by
    omega
  have hb_in : b.start ≤ a.start + i * elem_a + off_a ∧ a.start + i * elem_a + off_a < b.stop := by
    omega
  exact entry_exclusivity_disjoint_bytes a b hexcl (a.start + i * elem_a + off_a) ha_in hb_in

/-- Theorem 4: Validated `IBSL` v1 `SlabView<Row>` field access `rows + i * stride + foff`
    of size `fsize` is strictly within `row_count * stride` whenever `i < row_count` and
    `foff + fsize ≤ stride`. -/
theorem slab_at_field_in_bounds
    (row_count stride foff fsize i : Nat)
    (hi : i < row_count)
    (hfield : foff + fsize ≤ stride) :
    i * stride + foff + fsize ≤ row_count * stride := by
  have h1 : (i + 1) * stride ≤ row_count * stride := Nat.mul_le_mul_right stride hi
  have h2 : (i + 1) * stride = i * stride + stride := Nat.succ_mul i stride
  omega

/-- Theorem 5 (v0.2): Validated `IBSL` v1 `StrSlice` field access (`ibx_slab_open` + `ibx_slab_read_str`):
    when `pool_off + pool_len ≤ total_bytes` and `str_off + str_len ≤ pool_len`,
    every byte index `k < str_len` reads strictly inside `0..total_bytes`. -/
theorem slab_str_slice_in_bounds
    (pool_off pool_len total_bytes str_off str_len k : Nat)
    (hpool : pool_off + pool_len ≤ total_bytes)
    (hstr : str_off + str_len ≤ pool_len)
    (hk : k < str_len) :
    pool_off + str_off + k < total_bytes := by
  omega

/-- Theorem 6 (v0.2): Bounds-checked little-endian binary read/write (`ibx_read_*_le` / `ibx_write_*_le`)
    with width `w` (`2`, `4`, or `8`) guarded by `0 ≤ off` and `off + w ≤ buf_len`
    accesses only in-bounds bytes `0 ≤ off + k < buf_len` for every `k < w`. -/
theorem binary_rw_width_in_bounds
    (off w buf_len k : Int)
    (h_nonneg : 0 ≤ off)
    (h_guard : off + w ≤ buf_len)
    (hk_lo : 0 ≤ k)
    (hk_hi : k < w) :
    0 ≤ off + k ∧ off + k < buf_len := by
  omega

/-- Theorem 7 (v0.2): Zero-copy `strSlice(base, start, stop)` guarded by
    `0 ≤ start ≤ stop ≤ base_len` guarantees every index `k` in `[0, stop - start)`
    maps to an in-bounds byte `start + k < base_len`. -/
theorem str_slice_subrange_sound
    (base_len start stop k : Nat)
    (h_order : start ≤ stop)
    (h_end : stop ≤ base_len)
    (hk : k < stop - start) :
    start + k < base_len := by
  omega

/-- Theorem 8 (v0.2.1): Constant positive stencil offset `buf[iv + c]` inside an upward counted loop
    with pre-loop guard `lim + max_off ≤ buf_len` and `0 ≤ c ≤ max_off` stays strictly in `0..buf_len`. -/
theorem bounds_eliminated_stencil_sound
    (init lim step buf_len c max_off : Int) (k : Nat)
    (h_init : 0 ≤ init)
    (h_step : 0 < step)
    (h_c_lo : 0 ≤ c)
    (h_c_hi : c ≤ max_off)
    (h_guard : lim + max_off ≤ buf_len)
    (h_cond : init + (k : Int) * step < lim) :
    0 ≤ init + (k : Int) * step + c ∧ init + (k : Int) * step + c < buf_len := by
  have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hprod : 0 ≤ (k : Int) * step := Int.mul_nonneg hk (Int.le_of_lt h_step)
  exact ⟨by omega, by omega⟩

/-- Theorem 9 (v0.2.1): Downward counted loop `for (iv = init; iv ≥ lim; iv -= step)` with
    `0 ≤ lim`, `step > 0`, and pre-loop guard `init + 1 + max_off ≤ buf_len` implies every
    iteration `iv = init - k * step ≥ lim` accesses `iv + c` strictly inside `0..buf_len`. -/
theorem bounds_eliminated_downward_sound
    (init lim step buf_len c max_off : Int) (k : Nat)
    (h_lim : 0 ≤ lim)
    (h_step : 0 < step)
    (h_c_lo : 0 ≤ c)
    (h_c_hi : c ≤ max_off)
    (h_guard : init + 1 + max_off ≤ buf_len)
    (h_cond : lim ≤ init - (k : Int) * step) :
    0 ≤ init - (k : Int) * step + c ∧ init - (k : Int) * step + c < buf_len := by
  have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hprod : 0 ≤ (k : Int) * step := Int.mul_nonneg hk (Int.le_of_lt h_step)
  exact ⟨by omega, by omega⟩

/-- Theorem 10 (v0.5 / LLP 0020.005 Milestone 2): Tier 1 DBM / Zone difference-constraint
    bounds soundness — if `0 ≤ x + off` and `x - buf_len ≤ -1 - off`, then `0 ≤ x + off < buf_len`. -/
theorem zone_diff_bounds_sound
    (x off buf_len : Int)
    (h_nonneg : 0 ≤ x + off)
    (h_diff : x - buf_len ≤ -1 - off) :
    0 ≤ x + off ∧ x + off < buf_len := by
  exact ⟨h_nonneg, by omega⟩

/-- Theorem 11 (v0.5 / LLP 0020.005 Milestone 2): Binary-search midpoint `lo + (hi - lo) / 2`
    is strictly in bounds `0 ≤ lo ≤ mid < hi ≤ buf_len` and strictly decreases `hi - lo` on
    both `lo' = mid + 1` and `hi' = mid` branches (`decreases(hi - lo)` soundness). -/
theorem midpoint_binary_search_in_bounds
    (lo hi buf_len : Int)
    (h_lo : 0 ≤ lo)
    (h_lt : lo < hi)
    (h_hi : hi ≤ buf_len) :
    let mid := lo + (hi - lo) / 2
    (0 ≤ mid ∧ mid < buf_len) ∧
    (hi - (mid + 1) < hi - lo ∧ 0 ≤ hi - (mid + 1)) ∧
    (mid - lo < hi - lo ∧ 0 ≤ mid - lo) := by
  dsimp only
  omega

/-- Theorem 12 (v0.5 / LLP 0020.005 G2): Widening a counted loop over `i32` bounds to `int64_t`
    guarantees `iv + step` stays strictly inside signed 64-bit bounds (zero C11 signed-overflow UB,
    even when `lim = INT32_MAX = 2^31 - 1` with `≤`). -/
theorem counted_for_i64_no_overflow
    (iv step : Int)
    (h_iv_lo : -(2 ^ 31 : Int) ≤ iv)
    (h_iv_hi : iv ≤ (2 ^ 31 : Int) - 1)
    (h_step_lo : -(2 ^ 30 : Int) ≤ step)
    (h_step_hi : step ≤ (2 ^ 30 : Int)) :
    -(2 ^ 63 : Int) ≤ iv + step ∧ iv + step ≤ (2 ^ 63 : Int) - 1 := by
  omega

/-- Theorem 13 (v0.5 / LLP 0020.005 G8 / Milestone 2): Exact `i53` arithmetic (`±(2^53 - 1)`)
    never overflows `int64_t` during addition/subtraction, and Tier 1 interval proofs
    `-(2^53 - 1) ≤ la + lb` and `ha + hb ≤ 2^53 - 1` soundly discharge runtime overflow checks. -/
theorem i53_checked_add_sound
    (a b la ha lb hb : Int)
    (ha_bounds : la ≤ a ∧ a ≤ ha)
    (hb_bounds : lb ≤ b ∧ b ≤ hb)
    (h_fit_lo : -(9007199254740991 : Int) ≤ la + lb)
    (h_fit_hi : ha + hb ≤ (9007199254740991 : Int)) :
    -(9007199254740991 : Int) ≤ a + b ∧ a + b ≤ (9007199254740991 : Int) := by
  omega

/-- Theorem 14 (v0.5 / LLP 0020.005 G6): Interprocedural exclusivity propagation — if parent
    buffers `a` and `b` are byte-disjoint (`ExclusivityHolds a b`), then any sub-view `sub`
    contained within `a` (such as `openSlab`, `strSlice`, or `slab.at(i).title`) is also
    byte-disjoint from `b`. -/
theorem subrange_disjoint_propagates
    (a sub b : ByteRange)
    (hexcl : ExclusivityHolds a b)
    (hsub_lo : a.start ≤ sub.start)
    (hsub_hi : sub.stop ≤ a.stop) :
    ExclusivityHolds sub b := by
  intro hoverlap
  apply hexcl
  exact ⟨by omega, by omega⟩

end IbexFormal.IbexTs
