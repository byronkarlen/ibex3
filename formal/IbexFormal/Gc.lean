/-
  Formal specification and machine-checked proofs for LLP 0002 Target 3:
  Contiguous 32-bit cage layout, single-compare generational write barrier,
  Cheney copying minor GC reachability/isomorphism preservation, and unified
  realm byte-cap accounting without unsigned overflow.

  Matches `crates/ibex-heap/src/gc.rs` and `crates/ibex-vm/src/dispatch_abi.h`
  (`check_write_barrier`).

  @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — generational GC, write barrier, and unified cap
  @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 3
-/

namespace IbexFormal.Gc

/-! ### Part 1: Contiguous 32-Bit Heap Cage & Single-Compare Write Barrier -/

/-- Default template region end (`64 KiB`, offset `0` reserved as null sentinel). -/
def TEMPLATE_END : UInt32 := 65536

-- 32-bit SmallValue tags (exact lockstep with `crates/ibex-vm/src/dispatch_abi.h`)
def STAG_MASK         : UInt32 := 7
def STAG_OBJECT       : UInt32 := 0
def STAG_STRING       : UInt32 := 1
def STAG_BIGINT       : UInt32 := 2
def STAG_BOXED_DOUBLE : UInt32 := 3
def STAG_SMI          : UInt32 := 4
def STAG_CELL         : UInt32 := 5
def STAG_SYM_OR_CAP   : UInt32 := 6
def STAG_IMMEDIATE    : UInt32 := 7

/-- Contiguous 32-bit cage layout:
    - `[0, templateEnd)`: fixed intrinsic template block (offset 0 = null sentinel)
    - `[nurseryStart, nurseryEnd)`: contiguous bump-pointer young generation
    - `[nurseryEnd, cageEnd)`: old generation (two compacting semi-spaces) -/
structure CageLayout where
  templateEnd : UInt32
  nurseryStart : UInt32
  nurseryEnd : UInt32
  cageEnd : UInt32
  hTemplatePos : (0 : UInt32) < templateEnd
  hTemplateLeNursery : templateEnd ≤ nurseryStart
  hNurseryLeEnd : nurseryStart ≤ nurseryEnd
  hNurseryLeCage : nurseryEnd ≤ cageEnd

def CageLayout.nurserySize (L : CageLayout) : UInt32 := L.nurseryEnd - L.nurseryStart
def CageLayout.inTemplate  (L : CageLayout) (off : UInt32) : Prop := off < L.templateEnd
def CageLayout.inNursery   (L : CageLayout) (off : UInt32) : Prop := L.nurseryStart ≤ off ∧ off < L.nurseryEnd
def CageLayout.inOldGen    (L : CageLayout) (off : UInt32) : Prop := L.nurseryEnd ≤ off ∧ off < L.cageEnd
def CageLayout.inCage      (L : CageLayout) (off : UInt32) : Prop := off < L.cageEnd

def CageLayout.isNurseryBool (L : CageLayout) (off : UInt32) : Bool :=
  decide (L.nurseryStart ≤ off) && decide (off < L.nurseryEnd)

theorem CageLayout.isNurseryBool_iff (L : CageLayout) (off : UInt32) :
    L.isNurseryBool off = true ↔ L.inNursery off := by
  simp [CageLayout.isNurseryBool, CageLayout.inNursery]

/-- The three cage regions (`template`, `nursery`, `oldGen`) are pairwise disjoint,
    and every nursery offset is strictly nonzero (cannot alias `HeapPtr32::NULL`). -/
theorem CageLayout.regions_disjoint (L : CageLayout) (off : UInt32) :
    (L.inTemplate off → ¬ L.inNursery off) ∧
    (L.inNursery off → ¬ L.inOldGen off) ∧
    (L.inTemplate off → ¬ L.inOldGen off) ∧
    (L.inNursery off → off ≠ 0) := by
  have h0 : 0 < L.templateEnd.toNat := L.hTemplatePos
  have h1 : L.templateEnd.toNat ≤ L.nurseryStart.toNat := L.hTemplateLeNursery
  have h2 : L.nurseryStart.toNat ≤ L.nurseryEnd.toNat := L.hNurseryLeEnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ht hn; have : off.toNat < L.templateEnd.toNat := ht; have : L.nurseryStart.toNat ≤ off.toNat := hn.1; omega
  · intro hn ho; have : off.toNat < L.nurseryEnd.toNat := hn.2; have : L.nurseryEnd.toNat ≤ off.toNat := ho.1; omega
  · intro ht ho; have : off.toNat < L.templateEnd.toNat := ht; have : L.nurseryEnd.toNat ≤ off.toNat := ho.1; omega
  · intro hn hzero; have hn' : L.nurseryStart.toNat ≤ off.toNat := hn.1; subst hzero; simp at hn'; omega

private theorem u32_sub_ge_bool (ns ne x : UInt32) (hle : ns ≤ ne) :
    decide (ne - ns ≤ x - ns) = (decide (x < ns) || decide (ne ≤ x)) := by
  have hsz : UInt32.size = 4294967296 := rfl
  have hns : ns.toNat < UInt32.size := ns.toBitVec.isLt
  have hne : ne.toNat < UInt32.size := ne.toBitVec.isLt
  have hx : x.toNat < UInt32.size := x.toBitVec.isLt
  have hleN : ns.toNat ≤ ne.toNat := hle
  have hsub1 : (ne - ns).toNat = ne.toNat - ns.toNat := by
    rw [UInt32.toNat_sub]; omega
  have hsub2 : (x - ns).toNat = if ns.toNat ≤ x.toNat then x.toNat - ns.toNat else UInt32.size - ns.toNat + x.toNat := by
    rw [UInt32.toNat_sub]
    by_cases h : ns.toNat ≤ x.toNat
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  change (ne - ns).toNat ≤ (x - ns).toNat ↔ (x.toNat < ns.toNat ∨ ne.toNat ≤ x.toNat)
  rw [hsub1, hsub2]
  split <;> omega

private theorem u32_sub_lt_bool (ns ne x : UInt32) (hle : ns ≤ ne) :
    decide (x - ns < ne - ns) = (decide (ns ≤ x) && decide (x < ne)) := by
  have hsz : UInt32.size = 4294967296 := rfl
  have hns : ns.toNat < UInt32.size := ns.toBitVec.isLt
  have hne : ne.toNat < UInt32.size := ne.toBitVec.isLt
  have hx : x.toNat < UInt32.size := x.toBitVec.isLt
  have hleN : ns.toNat ≤ ne.toNat := hle
  have hsub1 : (ne - ns).toNat = ne.toNat - ns.toNat := by
    rw [UInt32.toNat_sub]; omega
  have hsub2 : (x - ns).toNat = if ns.toNat ≤ x.toNat then x.toNat - ns.toNat else UInt32.size - ns.toNat + x.toNat := by
    rw [UInt32.toNat_sub]
    by_cases h : ns.toNat ≤ x.toNat
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  change (x - ns).toNat < (ne - ns).toNat ↔ (ns.toNat ≤ x.toNat ∧ x.toNat < ne.toNat)
  rw [hsub1, hsub2]
  split <;> omega

/-- Soundness of the single unsigned range check in `dispatch_abi.h` (`check_write_barrier`):
    - `(containerOff - nurseryStart) >= nurserySize` iff `containerOff < nurseryStart ∨ containerOff >= nurseryEnd`.
    - `(targetOff - nurseryStart) < nurserySize` iff `nurseryStart ≤ targetOff ∧ targetOff < nurseryEnd`. -/
theorem write_barrier_single_compare_sound (L : CageLayout)
    (containerOff targetOff : UInt32) :
    ((containerOff - L.nurseryStart >= L.nurserySize) ↔
      (containerOff < L.nurseryStart ∨ containerOff >= L.nurseryEnd)) ∧
    ((targetOff - L.nurseryStart < L.nurserySize) ↔
      (L.nurseryStart ≤ targetOff ∧ targetOff < L.nurseryEnd)) := by
  unfold CageLayout.nurserySize
  have h1 := congrArg (· = true) (u32_sub_ge_bool L.nurseryStart L.nurseryEnd containerOff L.hNurseryLeEnd)
  have h2 := congrArg (· = true) (u32_sub_lt_bool L.nurseryStart L.nurseryEnd targetOff L.hNurseryLeEnd)
  exact ⟨by simpa [ge_iff_le] using h1, by simpa using h2⟩

/-! ### Part 2: SmallValue Write Barrier & Remembered-Set Completeness -/

/-- Exact match to `tag <= STAG_BOXED_DOUBLE || tag == STAG_CELL` in `dispatch_abi.h`. -/
def svIsPointer (sv : UInt32) : Bool :=
  let tag := sv &&& STAG_MASK
  decide (tag ≤ STAG_BOXED_DOUBLE) || (tag == STAG_CELL)

/-- Exact match to `sv & ~7u` in `dispatch_abi.h`. -/
def svTarget (sv : UInt32) : UInt32 := sv &&& (~~~STAG_MASK)

/-- Exact model of `check_write_barrier` in `crates/ibex-vm/src/dispatch_abi.h`. -/
def checkWriteBarrier (L : CageLayout) (containerOff sv : UInt32) : Bool :=
  if containerOff - L.nurseryStart >= L.nurserySize then
    if svIsPointer sv then
      let target := svTarget sv
      if target != 0 && decide (target - L.nurseryStart < L.nurserySize) then true else false
    else false
  else false

/-- Exact model of `Heap::write_barrier_sv` in `crates/ibex-heap/src/gc.rs`. -/
def rustWriteBarrier (L : CageLayout) (containerOff sv : UInt32) : Bool :=
  !L.isNurseryBool containerOff && svIsPointer sv && (svTarget sv != 0) && L.isNurseryBool (svTarget sv)

/-- The C single-compare fast-path `checkWriteBarrier` is bit-for-bit equivalent
    to Rust's `Heap::write_barrier_sv`. -/
theorem checkWriteBarrier_eq_rustWriteBarrier (L : CageLayout) (containerOff sv : UInt32) :
    checkWriteBarrier L containerOff sv = rustWriteBarrier L containerOff sv := by
  have hnotNursery :
      decide (L.nurserySize ≤ containerOff - L.nurseryStart) = !L.isNurseryBool containerOff := by
    unfold CageLayout.nurserySize CageLayout.isNurseryBool
    rw [u32_sub_ge_bool L.nurseryStart L.nurseryEnd containerOff L.hNurseryLeEnd]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
    change (containerOff.toNat < L.nurseryStart.toNat ∨ L.nurseryEnd.toNat ≤ containerOff.toNat) ↔
      (¬ L.nurseryStart.toNat ≤ containerOff.toNat ∨ ¬ containerOff.toNat < L.nurseryEnd.toNat)
    omega
  have hinNursery :
      decide (svTarget sv - L.nurseryStart < L.nurserySize) = L.isNurseryBool (svTarget sv) := by
    unfold CageLayout.nurserySize CageLayout.isNurseryBool
    exact u32_sub_lt_bool L.nurseryStart L.nurseryEnd (svTarget sv) L.hNurseryLeEnd
  unfold checkWriteBarrier rustWriteBarrier
  have hge :
      (if containerOff - L.nurseryStart ≥ L.nurserySize then
        if svIsPointer sv = true then
          if (svTarget sv != 0) && decide (svTarget sv - L.nurseryStart < L.nurserySize) then true else false
        else false
      else false) =
      (if decide (L.nurserySize ≤ containerOff - L.nurseryStart) = true then
        if svIsPointer sv = true then
          if (svTarget sv != 0) && decide (svTarget sv - L.nurseryStart < L.nurserySize) then true else false
        else false
      else false) := by simp [ge_iff_le]
  dsimp only
  rw [hge, hnotNursery, hinNursery]
  cases L.isNurseryBool containerOff <;> cases svIsPointer sv <;>
    cases (svTarget sv != 0) <;> cases L.isNurseryBool (svTarget sv) <;> rfl

/-- Writes to a nursery container never fire the write barrier. -/
theorem checkWriteBarrier_false_in_nursery (L : CageLayout) (containerOff sv : UInt32)
    (h : L.inNursery containerOff) :
    checkWriteBarrier L containerOff sv = false := by
  rw [checkWriteBarrier_eq_rustWriteBarrier]
  unfold rustWriteBarrier
  simp [(L.isNurseryBool_iff containerOff).mpr h]

/-- Abstract mutator state tracking heap cell `SmallValue` slots and the remembered set. -/
structure BarrierHeap where
  slots : UInt32 → Nat → UInt32
  remembered : List UInt32

/-- Store `sv` into slot `idx` of `containerOff` and run `checkWriteBarrier`. -/
def storeFieldWithBarrier (L : CageLayout) (h : BarrierHeap)
    (containerOff : UInt32) (idx : Nat) (sv : UInt32) : BarrierHeap :=
  { slots := fun c i => if c = containerOff ∧ i = idx then sv else h.slots c i
    remembered := if checkWriteBarrier L containerOff sv then containerOff :: h.remembered else h.remembered }

/-- Generational remembered-set completeness invariant:
    every non-nursery cell holding a `SmallValue` pointer into the nursery is in `remembered`. -/
def RememberedComplete (L : CageLayout) (h : BarrierHeap) : Prop :=
  ∀ containerOff idx,
    ¬ L.inNursery containerOff →
    svIsPointer (h.slots containerOff idx) = true →
    L.inNursery (svTarget (h.slots containerOff idx)) →
    containerOff ∈ h.remembered

/-- Any store into a non-nursery container of a nursery `SmallValue` pointer fires
    `checkWriteBarrier` and adds `containerOff` to the remembered set; moreover,
    `storeFieldWithBarrier` preserves the global `RememberedComplete` invariant for
    all stores (young or old, pointer or non-pointer). -/
theorem write_barrier_captures_all_old_to_young (L : CageLayout) (h : BarrierHeap)
    (containerOff : UInt32) (idx : Nat) (sv : UInt32) :
    (¬ L.inNursery containerOff →
      svIsPointer sv = true →
      L.inNursery (svTarget sv) →
      checkWriteBarrier L containerOff sv = true ∧
      containerOff ∈ (storeFieldWithBarrier L h containerOff idx sv).remembered) ∧
    (RememberedComplete L h →
      RememberedComplete L (storeFieldWithBarrier L h containerOff idx sv)) := by
  have hfire :
      ¬ L.inNursery containerOff → svIsPointer sv = true → L.inNursery (svTarget sv) →
      checkWriteBarrier L containerOff sv = true := by
    intro hnotN hptr htargN
    rw [checkWriteBarrier_eq_rustWriteBarrier]
    unfold rustWriteBarrier
    have hcFalse : L.isNurseryBool containerOff = false := by
      cases hcb : L.isNurseryBool containerOff
      · rfl
      · exact absurd ((L.isNurseryBool_iff containerOff).mp hcb) hnotN
    have htTrue := (L.isNurseryBool_iff (svTarget sv)).mpr htargN
    have htNeZero : (svTarget sv != 0) = true := by
      simp [bne_iff_ne, (L.regions_disjoint (svTarget sv)).2.2.2 htargN]
    simp [hcFalse, hptr, htNeZero, htTrue]
  constructor
  · intro hnotN hptr htargN
    have hf := hfire hnotN hptr htargN
    exact ⟨hf, by simp [storeFieldWithBarrier, hf]⟩
  · intro hinv c i hcNotN hslotPtr hslotTargN
    unfold storeFieldWithBarrier at hslotPtr hslotTargN ⊢
    dsimp only at hslotPtr hslotTargN ⊢
    by_cases hci : c = containerOff ∧ i = idx
    · rcases hci with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte] at hslotPtr hslotTargN
      simp [hfire hcNotN hslotPtr hslotTargN]
    · simp only [hci, ↓reduceIte] at hslotPtr hslotTargN
      have hmem := hinv c i hcNotN hslotPtr hslotTargN
      split
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem

/-! ### Part 3: Cheney Copying Minor GC Reachability & Isomorphism Preservation -/

/-- Field value inside a heap cell: either a non-pointer scalar/immediate or an in-cage pointer. -/
inductive FieldVal where
  | nonPtr (v : Nat)
  | ptr (a : Nat)
  deriving DecidableEq, Repr

/-- Heap cell carrying non-pointer payload data and a list of traceable fields. -/
structure Cell where
  payload : Nat
  fields : List FieldVal
  deriving DecidableEq, Repr

/-- Apply a pointer relocation function to a field, leaving non-pointer values untouched. -/
def mapField (f : Nat → Nat) : FieldVal → FieldVal
  | .nonPtr v => .nonPtr v
  | .ptr a => .ptr (f a)

/-- Finite heap graph snapshot immediately before a minor collection. -/
structure MinorHeap where
  nurseryStart : Nat
  nurseryEnd : Nat
  oldPtr : Nat
  cells : Nat → Option Cell
  roots : List Nat
  remembered : List Nat

def MinorHeap.inNursery (h : MinorHeap) (a : Nat) : Prop := h.nurseryStart ≤ a ∧ a < h.nurseryEnd
def MinorHeap.isNursery (h : MinorHeap) (a : Nat) : Bool := decide (h.nurseryStart ≤ a) && decide (a < h.nurseryEnd)

theorem MinorHeap.isNursery_iff (h : MinorHeap) (a : Nat) :
    h.isNursery a = true ↔ h.inNursery a := by
  simp [MinorHeap.isNursery, MinorHeap.inNursery]

/-- Well-formedness preconditions on a heap before minor GC (including remembered-set completeness). -/
structure MinorHeapWF (h : MinorHeap) : Prop where
  hNurseryOrder : h.nurseryStart ≤ h.nurseryEnd
  hOldAfterNursery : h.nurseryEnd ≤ h.oldPtr
  hFreshAbove : ∀ a, h.oldPtr ≤ a → h.cells a = none
  hRootsAlloc : ∀ r ∈ h.roots, h.cells r ≠ none
  hClosed : ∀ a c b, h.cells a = some c → .ptr b ∈ c.fields → h.cells b ≠ none
  hRemComplete : ∀ a c b,
    ¬ h.inNursery a → h.cells a = some c → .ptr b ∈ c.fields → h.inNursery b → a ∈ h.remembered

theorem MinorHeapWF.lt_oldPtr_of_alloc {h : MinorHeap} (hwf : MinorHeapWF h) {a : Nat}
    (ha : h.cells a ≠ none) : a < h.oldPtr :=
  match Nat.lt_or_ge a h.oldPtr with
  | .inl hlt => hlt
  | .inr hge => absurd (hwf.hFreshAbove a hge) ha

/-- Graph reachability from a list of root addresses. -/
inductive ReachableFrom (cells : Nat → Option Cell) (roots : List Nat) : Nat → Prop where
  | root {r : Nat} (hr : r ∈ roots) : ReachableFrom cells roots r
  | step {a b : Nat} {c : Cell}
      (ha : ReachableFrom cells roots a) (hc : cells a = some c) (hf : .ptr b ∈ c.fields) :
      ReachableFrom cells roots b

/-- Mutable state threaded through Cheney minor evacuation. -/
structure EvacState where
  cells : Nat → Option Cell
  fwd : Nat → Option Nat
  nextOld : Nat

/-- Total relocation map induced by forwarding table `fwd`:
    forwarded nursery cells move to their old-gen copy; non-nursery cells stay in place. -/
def reloc (nStart nEnd : Nat) (fwd : Nat → Option Nat) (a : Nat) : Nat :=
  if nStart ≤ a ∧ a < nEnd then
    match fwd a with
    | some a' => a'
    | none => a
  else a

/-- Evacuate a single address `a` from the nursery into old gen (`MinorEvac::visit_ptr`). -/
def evacPtr (h : MinorHeap) (st : EvacState) (a : Nat) : EvacState × Nat :=
  if h.isNursery a then
    match st.fwd a with
    | some dst => (st, dst)
    | none =>
      match h.cells a with
      | some c =>
        let dst := st.nextOld
        ({ cells := fun x => if x = dst then some c else st.cells x
           fwd := fun x => if x = a then some dst else st.fwd x
           nextOld := dst + 1 }, dst)
      | none => (st, a)
  else (st, a)

def evacField (h : MinorHeap) (st : EvacState) : FieldVal → EvacState × FieldVal
  | .nonPtr v => (st, .nonPtr v)
  | .ptr a => let (st', a') := evacPtr h st a; (st', .ptr a')

def evacFields (h : MinorHeap) (st : EvacState) : List FieldVal → EvacState × List FieldVal
  | [] => (st, [])
  | f :: fs =>
    let (st₁, f') := evacField h st f
    let (st₂, fs') := evacFields h st₁ fs
    (st₂, f' :: fs')

def evacRoots (h : MinorHeap) (st : EvacState) : List Nat → EvacState × List Nat
  | [] => (st, [])
  | r :: rs =>
    let (st₁, r') := evacPtr h st r
    let (st₂, rs') := evacRoots h st₁ rs
    (st₂, r' :: rs')

/-- Scan all fields of cell `a` in place, evacuating any nursery pointers (`scan_cell_pointers`). -/
def scanCell (h : MinorHeap) (st : EvacState) (a : Nat) : EvacState :=
  match st.cells a with
  | none => st
  | some c =>
    let (st', fs') := evacFields h st c.fields
    { st' with cells := fun x => if x = a then some { c with fields := fs' } else st'.cells x }

/-- Phase 2: scan every remembered non-nursery container. -/
def scanRemembered (h : MinorHeap) (st : EvacState) : List Nat → EvacState
  | [] => st
  | r :: rs =>
    let st₁ := if !h.isNursery r && decide (r < h.oldPtr) then scanCell h st r else st
    scanRemembered h st₁ rs

/-- Phase 3: Cheney breadth-first scan of newly evacuated old-gen cells `[scanPtr, st.nextOld)`. -/
def cheneyLoop (h : MinorHeap) : Nat → Nat → EvacState → Nat × EvacState
  | 0, scanPtr, st => (scanPtr, st)
  | fuel + 1, scanPtr, st =>
    if scanPtr < st.nextOld then cheneyLoop h fuel (scanPtr + 1) (scanCell h st scanPtr)
    else (scanPtr, st)

/-- Phase 4: reset the nursery bump pointer (clearing all nursery cells). -/
def clearNursery (h : MinorHeap) (cells : Nat → Option Cell) : Nat → Option Cell :=
  fun a => if h.isNursery a then none else cells a

/-- Result of running full stop-the-world Cheney minor GC on `h`. -/
structure MinorGcResult where
  cells : Nat → Option Cell
  roots : List Nat
  fwd : Nat → Option Nat
  finalScanPtr : Nat
  finalNextOld : Nat

/-- Complete minor GC matching `Heap::collect_minor` in `crates/ibex-heap/src/gc.rs`. -/
def runMinorGc (h : MinorHeap) : MinorGcResult :=
  let st0 : EvacState := { cells := h.cells, fwd := fun _ => none, nextOld := h.oldPtr }
  let (st1, roots') := evacRoots h st0 h.roots
  let st2 := scanRemembered h st1 h.remembered
  let (finalScan, st3) := cheneyLoop h (h.nurseryEnd - h.nurseryStart) h.oldPtr st2
  { cells := clearNursery h st3.cells
    roots := roots'
    fwd := st3.fwd
    finalScanPtr := finalScan
    finalNextOld := st3.nextOld }

/-! #### Cheney Evacuation Invariants & Lemmas -/

def countUnfwd (nStart nEnd : Nat) (fwd : Nat → Option Nat) : Nat :=
  (List.range (nEnd - nStart)).countP (fun i => (fwd (nStart + i)).isNone)

private theorem countP_update_some {n k : Nat} {p : Nat → Bool}
    (hk : k < n) (hpk : p k = true) :
    (List.range n).countP (fun i => if i = k then false else p i) + 1 =
    (List.range n).countP p := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    by_cases hkm : k = m
    · subst hkm
      have hsame : (List.range k).countP (fun i => if i = k then false else p i) =
                   (List.range k).countP p := by
        apply List.countP_congr
        intro x hx; rw [List.mem_range] at hx; simp [Nat.ne_of_lt hx]
      rw [hsame]; simp [hpk]
    · have hstep := ih (by omega : k < m) hpk
      have hne : m ≠ k := Ne.symm hkm
      simp only [hne, ↓reduceIte]; omega

private theorem countUnfwd_dec (nStart nEnd a dst : Nat) (fwd : Nat → Option Nat)
    (hin : nStart ≤ a ∧ a < nEnd) (hnone : fwd a = none) :
    countUnfwd nStart nEnd (fun x => if x = a then some dst else fwd x) + 1 =
    countUnfwd nStart nEnd fwd := by
  unfold countUnfwd
  have hfn :
      (fun i => (if nStart + i = a then some dst else fwd (nStart + i)).isNone) =
      (fun i => if i = a - nStart then false else (fwd (nStart + i)).isNone) := by
    funext i
    by_cases hi : i = a - nStart
    · subst hi; simp [show nStart + (a - nStart) = a by omega]
    · simp [hi, show nStart + i ≠ a by omega]
  rw [hfn]
  exact countP_update_some (by omega) (by simp [show nStart + (a - nStart) = a by omega, hnone])

def FwdExtends (fwd₁ fwd₂ : Nat → Option Nat) : Prop :=
  ∀ a dst, fwd₁ a = some dst → fwd₂ a = some dst

theorem FwdExtends.refl (fwd : Nat → Option Nat) : FwdExtends fwd fwd := fun _ _ h => h
theorem FwdExtends.trans {f₁ f₂ f₃ : Nat → Option Nat}
    (h12 : FwdExtends f₁ f₂) (h23 : FwdExtends f₂ f₃) : FwdExtends f₁ f₃ :=
  fun a dst h => h23 a dst (h12 a dst h)

theorem reloc_eq_of_fwdExtends {nStart nEnd : Nat} {f₁ f₂ : Nat → Option Nat}
    (hext : FwdExtends f₁ f₂) {a : Nat}
    (hcov : (nStart ≤ a ∧ a < nEnd) → ∃ dst, f₁ a = some dst) :
    reloc nStart nEnd f₂ a = reloc nStart nEnd f₁ a := by
  unfold reloc
  split
  · rename_i hin; obtain ⟨dst, hdst⟩ := hcov hin; rw [hdst, hext a dst hdst]
  · rfl

private theorem map_reloc_eq_of_fwdExtends {nStart nEnd : Nat} {f₁ f₂ : Nat → Option Nat}
    (hext : FwdExtends f₁ f₂) (fs : List FieldVal)
    (hcov : ∀ b, .ptr b ∈ fs → (nStart ≤ b ∧ b < nEnd) → ∃ dst, f₁ b = some dst) :
    fs.map (mapField (reloc nStart nEnd f₁)) = fs.map (mapField (reloc nStart nEnd f₂)) := by
  apply List.map_congr_left
  intro fv hfv
  cases fv with
  | nonPtr v => rfl
  | ptr b => simp only [mapField]; congr 1; exact (reloc_eq_of_fwdExtends hext (hcov b hfv)).symm

/-- Core invariant maintained across all three phases of Cheney minor GC. -/
structure EvacInv (h : MinorHeap) (scanPtr : Nat) (scannedOld : Nat → Prop) (st : EvacState) : Prop where
  hScanBounds : h.oldPtr ≤ scanPtr ∧ scanPtr ≤ st.nextOld
  hConservation : st.nextOld + countUnfwd h.nurseryStart h.nurseryEnd st.fwd =
                  h.oldPtr + (h.nurseryEnd - h.nurseryStart)
  hFwdDom : ∀ a dst, st.fwd a = some dst →
    h.inNursery a ∧ h.cells a ≠ none ∧ h.oldPtr ≤ dst ∧ dst < st.nextOld
  hFwdInj : ∀ a₁ a₂ dst, st.fwd a₁ = some dst → st.fwd a₂ = some dst → a₁ = a₂
  hFwdSurj : ∀ dst, h.oldPtr ≤ dst → dst < st.nextOld → ∃ a, st.fwd a = some dst
  hFreshAbove : ∀ a, st.nextOld ≤ a → st.cells a = none
  hCopiedUnscanned : ∀ a dst c,
    st.fwd a = some dst → scanPtr ≤ dst → h.cells a = some c → st.cells dst = some c
  hCopiedScanned : ∀ a dst c,
    st.fwd a = some dst → dst < scanPtr → h.cells a = some c →
    (∀ b, .ptr b ∈ c.fields → h.inNursery b → ∃ b', st.fwd b = some b') ∧
    st.cells dst = some { c with fields := c.fields.map (mapField (reloc h.nurseryStart h.nurseryEnd st.fwd)) }
  hOldUntouched : ∀ a, ¬ h.inNursery a → a < h.oldPtr → ¬ scannedOld a → st.cells a = h.cells a
  hOldScanned : ∀ a, ¬ h.inNursery a → a < h.oldPtr → scannedOld a →
    match h.cells a with
    | none => st.cells a = none
    | some c =>
      (∀ b, .ptr b ∈ c.fields → h.inNursery b → ∃ b', st.fwd b = some b') ∧
      st.cells a = some { c with fields := c.fields.map (mapField (reloc h.nurseryStart h.nurseryEnd st.fwd)) }

theorem evacInv_init (h : MinorHeap) (hwf : MinorHeapWF h) :
    EvacInv h h.oldPtr (fun _ => False) { cells := h.cells, fwd := fun _ => none, nextOld := h.oldPtr } := by
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, (by unfold countUnfwd; simp),
    (fun _ _ hn => nomatch hn), (fun _ _ _ hn => nomatch hn), ?_, hwf.hFreshAbove,
    (fun _ _ _ hn => nomatch hn), (fun _ _ _ hn => nomatch hn), (fun _ _ _ _ => rfl),
    (fun _ _ _ hf => False.elim hf)⟩
  intro dst h1 h2; dsimp at h2; omega

/-- `evacPtr` preserves `EvacInv`, extends `fwd` monotonically, and resolves `a` to `reloc st'.fwd a`. -/
theorem evacPtr_preserves (h : MinorHeap)
    {scanPtr : Nat} {scannedOld : Nat → Prop} {st : EvacState}
    (hinv : EvacInv h scanPtr scannedOld st)
    (a : Nat) (halloc : h.cells a ≠ none) :
    let res := evacPtr h st a
    EvacInv h scanPtr scannedOld res.1 ∧
    FwdExtends st.fwd res.1.fwd ∧
    res.2 = reloc h.nurseryStart h.nurseryEnd res.1.fwd a ∧
    (h.inNursery a → ∃ dst, res.1.fwd a = some dst) ∧
    (∀ x, x < st.nextOld → res.1.cells x = st.cells x) ∧
    st.nextOld ≤ res.1.nextOld := by
  unfold evacPtr
  by_cases hn : h.isNursery a = true
  · simp only [hn, ↓reduceIte]
    have hin : h.inNursery a := (h.isNursery_iff a).mp hn
    cases hfwd : st.fwd a with
    | some dst =>
      refine ⟨hinv, FwdExtends.refl _, ?_, fun _ => ⟨dst, hfwd⟩, fun _ _ => rfl, Nat.le_refl _⟩
      unfold reloc; simp [hin.1, hin.2, hfwd]
    | none =>
      cases hcell : h.cells a with
      | none => exact absurd hcell halloc
      | some c =>
        dsimp only
        have hsb1 := hinv.hScanBounds.1
        have hsb2 := hinv.hScanBounds.2
        have hext : FwdExtends st.fwd (fun x => if x = a then some st.nextOld else st.fwd x) := by
          intro x d hx
          by_cases hxa : x = a
          · subst hxa; rw [hfwd] at hx; cases hx
          · simp [hxa, hx]
        have hcons : (st.nextOld + 1) +
            countUnfwd h.nurseryStart h.nurseryEnd (fun x => if x = a then some st.nextOld else st.fwd x) =
            h.oldPtr + (h.nurseryEnd - h.nurseryStart) := by
          have hdec := countUnfwd_dec h.nurseryStart h.nurseryEnd a st.nextOld st.fwd hin hfwd
          have hprev := hinv.hConservation; omega
        have hinv' : EvacInv h scanPtr scannedOld
            { cells := fun x => if x = st.nextOld then some c else st.cells x
              fwd := fun x => if x = a then some st.nextOld else st.fwd x
              nextOld := st.nextOld + 1 } := by
          refine ⟨⟨hsb1, by dsimp only; omega⟩, hcons, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x d hx; dsimp only at hx
            by_cases hxa : x = a
            · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
              exact ⟨hin, halloc, by omega, Nat.lt_succ_self _⟩
            · simp only [hxa, ↓reduceIte] at hx
              obtain ⟨h1, h2, h3, h4⟩ := hinv.hFwdDom x d hx
              exact ⟨h1, h2, h3, Nat.lt_succ_of_lt h4⟩
          · intro x₁ x₂ d hx₁ hx₂; dsimp only at hx₁ hx₂
            by_cases h1 : x₁ = a <;> by_cases h2 : x₂ = a
            · rw [h1, h2]
            · simp only [h1, ↓reduceIte, Option.some.injEq] at hx₁; simp only [h2, ↓reduceIte] at hx₂
              subst hx₁; have := (hinv.hFwdDom x₂ st.nextOld hx₂).2.2.2; omega
            · simp only [h1, ↓reduceIte] at hx₁; simp only [h2, ↓reduceIte, Option.some.injEq] at hx₂
              subst hx₂; have := (hinv.hFwdDom x₁ st.nextOld hx₁).2.2.2; omega
            · simp only [h1, ↓reduceIte] at hx₁; simp only [h2, ↓reduceIte] at hx₂
              exact hinv.hFwdInj x₁ x₂ d hx₁ hx₂
          · intro d hd1 hd2; dsimp only at hd2
            by_cases hdeq : d = st.nextOld
            · subst hdeq; exact ⟨a, by simp⟩
            · obtain ⟨x, hx⟩ := hinv.hFwdSurj d hd1 (by omega)
              exact ⟨x, hext x d hx⟩
          · intro x hx; dsimp only at hx ⊢
            simp only [show x ≠ st.nextOld by omega, ↓reduceIte]
            exact hinv.hFreshAbove x (by omega)
          · intro x d cx hx hdscan hcx; dsimp only at hx ⊢
            by_cases hxa : x = a
            · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
              rw [hcell] at hcx; injection hcx with hceq; subst hceq; simp
            · simp only [hxa, ↓reduceIte] at hx
              have hne : d ≠ st.nextOld := Nat.ne_of_lt (hinv.hFwdDom x d hx).2.2.2
              simp only [hne, ↓reduceIte]
              exact hinv.hCopiedUnscanned x d cx hx hdscan hcx
          · intro x d cx hx hdscan hcx; dsimp only at hx ⊢
            by_cases hxa : x = a
            · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; omega
            · simp only [hxa, ↓reduceIte] at hx
              obtain ⟨hcov, hstx⟩ := hinv.hCopiedScanned x d cx hx hdscan hcx
              have hne : d ≠ st.nextOld := Nat.ne_of_lt (hinv.hFwdDom x d hx).2.2.2
              refine ⟨fun b hbf hbn => let ⟨b', hb'⟩ := hcov b hbf hbn; ⟨b', hext b b' hb'⟩, ?_⟩
              simp only [hne, ↓reduceIte, hstx]
              congr 2; exact map_reloc_eq_of_fwdExtends hext cx.fields hcov
          · intro x hxn hxlt hnotSc
            simp only [show x ≠ st.nextOld by omega, ↓reduceIte]
            exact hinv.hOldUntouched x hxn hxlt hnotSc
          · intro x hxn hxlt hSc
            simp only [show x ≠ st.nextOld by omega, ↓reduceIte]
            have hprev := hinv.hOldScanned x hxn hxlt hSc
            cases hxc : h.cells x with
            | none => simpa [hxc] using hprev
            | some cx =>
              rw [hxc] at hprev; obtain ⟨hcov, hstx⟩ := hprev
              refine ⟨fun b hbf hbn => let ⟨b', hb'⟩ := hcov b hbf hbn; ⟨b', hext b b' hb'⟩, ?_⟩
              rw [hstx]; congr 2; exact map_reloc_eq_of_fwdExtends hext cx.fields hcov
        refine ⟨hinv', hext, ?_, fun _ => ⟨st.nextOld, by simp⟩,
          fun x hx => by simp [Nat.ne_of_lt hx], Nat.le_succ _⟩
        unfold reloc; simp [hin.1, hin.2]
  · simp only [hn]
    have hnotIn : ¬ h.inNursery a := fun hin => hn ((h.isNursery_iff a).mpr hin)
    have hnotAnd : ¬ (h.nurseryStart ≤ a ∧ a < h.nurseryEnd) := hnotIn
    refine ⟨hinv, FwdExtends.refl _, ?_, fun hin => absurd hin hnotIn, fun _ _ => rfl, Nat.le_refl _⟩
    unfold reloc; simp [hnotAnd]

/-- `evacFields` preserves `EvacInv`, forwards every nursery pointer in `fs`, and returns
    `fs.map (mapField (reloc st'.fwd))`. -/
theorem evacFields_preserves (h : MinorHeap)
    {scanPtr : Nat} {scannedOld : Nat → Prop} {st : EvacState}
    (hinv : EvacInv h scanPtr scannedOld st)
    (fs : List FieldVal) (hclosed : ∀ b, .ptr b ∈ fs → h.cells b ≠ none) :
    let res := evacFields h st fs
    EvacInv h scanPtr scannedOld res.1 ∧
    FwdExtends st.fwd res.1.fwd ∧
    (∀ b, .ptr b ∈ fs → h.inNursery b → ∃ dst, res.1.fwd b = some dst) ∧
    res.2 = fs.map (mapField (reloc h.nurseryStart h.nurseryEnd res.1.fwd)) ∧
    (∀ x, x < st.nextOld → res.1.cells x = st.cells x) ∧
    st.nextOld ≤ res.1.nextOld := by
  induction fs generalizing st with
  | nil =>
    exact ⟨hinv, FwdExtends.refl _, fun _ hm => absurd hm List.not_mem_nil, rfl, fun _ _ => rfl, Nat.le_refl _⟩
  | cons f fs ih =>
    cases f with
    | nonPtr v =>
      obtain ⟨hinv', hext', hcov', hmap', hcells', hnext'⟩ :=
        ih hinv (fun b hb => hclosed b (List.mem_cons_of_mem _ hb))
      refine ⟨hinv', hext', ?_, by simpa [evacFields, evacField, mapField] using hmap', hcells', hnext'⟩
      intro b hb hbn
      rcases List.mem_cons.mp hb with heq | hmem
      · cases heq
      · exact hcov' b hmem hbn
    | ptr a =>
      obtain ⟨hinv1, hext1, hrel1, hcov1, hcells1, hnext1⟩ :=
        evacPtr_preserves h hinv a (hclosed a (List.mem_cons_self ..))
      obtain ⟨hinv2, hext2, hcov2, hmap2, hcells2, hnext2⟩ :=
        ih hinv1 (fun b hb => hclosed b (List.mem_cons_of_mem _ hb))
      refine ⟨hinv2, hext1.trans hext2, ?_, ?_, ?_, Nat.le_trans hnext1 hnext2⟩
      · intro b hb hbn
        rcases List.mem_cons.mp hb with heq | hmem
        · injection heq with hba; subst hba
          obtain ⟨dst, hdst⟩ := hcov1 hbn; exact ⟨dst, hext2 b dst hdst⟩
        · exact hcov2 b hmem hbn
      · simp only [evacFields, evacField, List.map_cons, mapField]
        rw [hrel1, ← reloc_eq_of_fwdExtends hext2 hcov1, hmap2]
      · intro x hx
        simp only [evacFields, evacField]
        rw [hcells2 x (Nat.lt_of_lt_of_le hx hnext1), hcells1 x hx]

/-- `evacRoots` preserves `EvacInv`, forwards every nursery root, and relocates the root list. -/
theorem evacRoots_preserves (h : MinorHeap)
    {scanPtr : Nat} {scannedOld : Nat → Prop} {st : EvacState}
    (hinv : EvacInv h scanPtr scannedOld st)
    (rs : List Nat) (halloc : ∀ r ∈ rs, h.cells r ≠ none) :
    let res := evacRoots h st rs
    EvacInv h scanPtr scannedOld res.1 ∧
    FwdExtends st.fwd res.1.fwd ∧
    (∀ r ∈ rs, h.inNursery r → ∃ dst, res.1.fwd r = some dst) ∧
    res.2 = rs.map (reloc h.nurseryStart h.nurseryEnd res.1.fwd) := by
  induction rs generalizing st with
  | nil => exact ⟨hinv, FwdExtends.refl _, fun _ hm => absurd hm List.not_mem_nil, rfl⟩
  | cons r rs ih =>
    obtain ⟨hinv1, hext1, hrel1, hcov1, _, _⟩ :=
      evacPtr_preserves h hinv r (halloc r (List.mem_cons_self ..))
    obtain ⟨hinv2, hext2, hcov2, hmap2⟩ :=
      ih hinv1 (fun x hx => halloc x (List.mem_cons_of_mem _ hx))
    refine ⟨hinv2, hext1.trans hext2, ?_, ?_⟩
    · intro x hx hxn
      rcases List.mem_cons.mp hx with rfl | hmem
      · obtain ⟨dst, hdst⟩ := hcov1 hxn; exact ⟨dst, hext2 x dst hdst⟩
      · exact hcov2 x hmem hxn
    · simp only [evacRoots, List.map_cons]
      rw [hrel1, ← reloc_eq_of_fwdExtends hext2 hcov1, hmap2]

private theorem evacFields_noop_nonNursery (h : MinorHeap) (st : EvacState) (fs : List FieldVal)
    (hnoN : ∀ b, .ptr b ∈ fs → ¬ h.inNursery b) :
    evacFields h st fs = (st, fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | nonPtr v => simp [evacFields, evacField, ih (fun b hb => hnoN b (List.mem_cons_of_mem _ hb))]
    | ptr a =>
      have hbFalse : h.isNursery a = false := by
        cases hb : h.isNursery a
        · rfl
        · exact absurd ((h.isNursery_iff a).mp hb) (hnoN a (List.mem_cons_self ..))
      simp [evacFields, evacField, evacPtr, hbFalse, ih (fun b hb => hnoN b (List.mem_cons_of_mem _ hb))]

/-- Phase 2 step: scanning a non-nursery cell `r < h.oldPtr` preserves `EvacInv` and marks `r` scanned. -/
theorem scanOldCell_preserves (h : MinorHeap) (hwf : MinorHeapWF h)
    {scannedOld : Nat → Prop} {st : EvacState}
    (hinv : EvacInv h h.oldPtr scannedOld st)
    (r : Nat) (hrNotN : ¬ h.inNursery r) (hrLt : r < h.oldPtr) :
    EvacInv h h.oldPtr (fun x => x = r ∨ scannedOld x) (scanCell h st r) ∧
    FwdExtends st.fwd (scanCell h st r).fwd := by
  by_cases hsc : scannedOld r
  · have hprev := hinv.hOldScanned r hrNotN hrLt hsc
    have hnoop : scanCell h st r = st := by
      unfold scanCell
      cases hrc : h.cells r with
      | none => rw [hrc] at hprev; simp [hprev]
      | some c =>
        rw [hrc] at hprev; obtain ⟨hcov, hstr⟩ := hprev; rw [hstr]
        have hnoN : ∀ b, .ptr b ∈ c.fields.map (mapField (reloc h.nurseryStart h.nurseryEnd st.fwd)) →
            ¬ h.inNursery b := by
          intro b hb; rw [List.mem_map] at hb; obtain ⟨fv, hfv, heq⟩ := hb
          cases fv with
          | nonPtr v => simp [mapField] at heq
          | ptr a =>
            simp only [mapField, FieldVal.ptr.injEq] at heq; subst heq; unfold reloc
            split
            · rename_i hin; obtain ⟨dst, hdst⟩ := hcov a hfv hin; rw [hdst]; dsimp only
              have := (hinv.hFwdDom a dst hdst).2.2.1; have := hwf.hOldAfterNursery
              intro hn'; have := hn'.2; omega
            · rename_i hnot; exact hnot
        simp only [evacFields_noop_nonNursery h st _ hnoN]
        cases st with
        | mk cells fwd nextOld =>
          dsimp only at hstr ⊢; congr 1; funext x
          by_cases hxr : x = r
          · subst hxr; simp [hstr]
          · simp [hxr]
    rw [hnoop]
    exact ⟨{ hinv with
      hOldUntouched := fun a han halt hnot => hinv.hOldUntouched a han halt (fun hs => hnot (Or.inr hs))
      hOldScanned := fun a han halt hor => by
        rcases hor with rfl | hs
        · exact hinv.hOldScanned a han halt hsc
        · exact hinv.hOldScanned a han halt hs }, FwdExtends.refl _⟩
  · have hstr : st.cells r = h.cells r := hinv.hOldUntouched r hrNotN hrLt hsc
    unfold scanCell; rw [hstr]
    cases hrc : h.cells r with
    | none =>
      exact ⟨{ hinv with
        hOldUntouched := fun a han halt hnot => hinv.hOldUntouched a han halt (fun hs => hnot (Or.inr hs))
        hOldScanned := fun a han halt hor => by
          rcases hor with rfl | hs
          · simp [hrc, hstr]
          · exact hinv.hOldScanned a han halt hs }, FwdExtends.refl _⟩
    | some c =>
      dsimp only
      obtain ⟨hinv', hext, hcov, hmap, _, _⟩ :=
        evacFields_preserves h hinv c.fields (fun b hb => hwf.hClosed r c b hrc hb)
      have hsb2 := hinv'.hScanBounds.2
      refine ⟨⟨hinv'.hScanBounds, hinv'.hConservation, hinv'.hFwdDom, hinv'.hFwdInj, hinv'.hFwdSurj,
              ?_, ?_, ?_, ?_, ?_⟩, hext⟩
      · intro a ha; dsimp only at ha ⊢; simp only [show a ≠ r by omega, ↓reduceIte]; exact hinv'.hFreshAbove a ha
      · intro a dst ca ha hdscan hca
        simp only [show dst ≠ r by omega, ↓reduceIte]
        exact hinv'.hCopiedUnscanned a dst ca ha hdscan hca
      · intro a dst ca ha hdscan hca
        have := (hinv'.hFwdDom a dst ha).2.2.1
        simp only [show dst ≠ r by omega, ↓reduceIte]
        exact hinv'.hCopiedScanned a dst ca ha hdscan hca
      · intro a han halt hnot
        simp only [show a ≠ r by intro heq; exact hnot (Or.inl heq), ↓reduceIte]
        exact hinv'.hOldUntouched a han halt (fun hs => hnot (Or.inr hs))
      · intro a han halt hor
        by_cases har : a = r
        · subst har; simp only [hrc, ↓reduceIte]; exact ⟨hcov, by rw [hmap]⟩
        · simp only [har, ↓reduceIte]
          rcases hor with heq | hs
          · exact absurd heq har
          · exact hinv'.hOldScanned a han halt hs

theorem scanRemembered_preserves (h : MinorHeap) (hwf : MinorHeapWF h)
    {scannedOld : Nat → Prop} {st : EvacState}
    (hinv : EvacInv h h.oldPtr scannedOld st) (rs : List Nat) :
    EvacInv h h.oldPtr (fun x => (¬ h.inNursery x ∧ x < h.oldPtr ∧ x ∈ rs) ∨ scannedOld x)
      (scanRemembered h st rs) ∧
    FwdExtends st.fwd (scanRemembered h st rs).fwd := by
  induction rs generalizing scannedOld st with
  | nil =>
    exact ⟨{ hinv with
      hOldUntouched := fun a han halt hnot => hinv.hOldUntouched a han halt (fun hs => hnot (Or.inr hs))
      hOldScanned := fun a han halt hor => by
        rcases hor with ⟨_, _, hm⟩ | hs
        · cases hm
        · exact hinv.hOldScanned a han halt hs }, FwdExtends.refl _⟩
  | cons r rs ih =>
    unfold scanRemembered
    by_cases hcond : (!h.isNursery r && decide (r < h.oldPtr)) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      have hrNotN : ¬ h.inNursery r := fun hin => by
        have hb := (h.isNursery_iff r).mpr hin; rw [hcond.1] at hb; cases hb
      obtain ⟨hinv1, hext1⟩ := scanOldCell_preserves h hwf hinv r hrNotN hcond.2
      obtain ⟨hinv2, hext2⟩ := ih hinv1
      have hpred : ∀ x,
          ((¬ h.inNursery x ∧ x < h.oldPtr ∧ x ∈ rs) ∨ (x = r ∨ scannedOld x)) ↔
          ((¬ h.inNursery x ∧ x < h.oldPtr ∧ x ∈ r :: rs) ∨ scannedOld x) := by
        intro x; simp only [List.mem_cons]; constructor
        · rintro (⟨h1, h2, h3⟩ | rfl | hs)
          · exact Or.inl ⟨h1, h2, Or.inr h3⟩
          · exact Or.inl ⟨hrNotN, hcond.2, Or.inl rfl⟩
          · exact Or.inr hs
        · rintro (⟨h1, h2, rfl | h3⟩ | hs)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr (Or.inr hs)
      exact ⟨{ hinv2 with
        hOldUntouched := fun a han halt hnot => hinv2.hOldUntouched a han halt (fun hs => hnot ((hpred a).mp hs))
        hOldScanned := fun a han halt hs => hinv2.hOldScanned a han halt ((hpred a).mpr hs) }, hext1.trans hext2⟩
    · simp only [hcond]
      obtain ⟨hinv2, hext2⟩ := ih hinv
      have hnotR : ¬ (¬ h.inNursery r ∧ r < h.oldPtr) := fun ⟨h1, h2⟩ => by
        have hb : h.isNursery r = false := by
          cases hbr : h.isNursery r
          · rfl
          · exact absurd ((h.isNursery_iff r).mp hbr) h1
        exact hcond (by simp [hb, h2])
      have hpred : ∀ x,
          ((¬ h.inNursery x ∧ x < h.oldPtr ∧ x ∈ rs) ∨ scannedOld x) ↔
          ((¬ h.inNursery x ∧ x < h.oldPtr ∧ x ∈ r :: rs) ∨ scannedOld x) := by
        intro x; simp only [List.mem_cons]; constructor
        · rintro (⟨h1, h2, h3⟩ | hs)
          · exact Or.inl ⟨h1, h2, Or.inr h3⟩
          · exact Or.inr hs
        · rintro (⟨h1, h2, rfl | h3⟩ | hs)
          · exact absurd ⟨h1, h2⟩ hnotR
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr hs
      exact ⟨{ hinv2 with
        hOldUntouched := fun a han halt hnot => hinv2.hOldUntouched a han halt (fun hs => hnot ((hpred a).mp hs))
        hOldScanned := fun a han halt hs => hinv2.hOldScanned a han halt ((hpred a).mpr hs) }, hext2⟩

/-- Single Cheney scan step: scanning `scanPtr < st.nextOld` advances `scanPtr` by 1 and preserves `EvacInv`. -/
theorem cheneyStep_preserves (h : MinorHeap) (hwf : MinorHeapWF h)
    {scanPtr : Nat} {scannedOld : Nat → Prop} {st : EvacState}
    (hinv : EvacInv h scanPtr scannedOld st) (hlt : scanPtr < st.nextOld) :
    EvacInv h (scanPtr + 1) scannedOld (scanCell h st scanPtr) ∧
    FwdExtends st.fwd (scanCell h st scanPtr).fwd := by
  obtain ⟨src, hfwdSrc⟩ := hinv.hFwdSurj scanPtr hinv.hScanBounds.1 hlt
  have hsrcAlloc : h.cells src ≠ none := (hinv.hFwdDom src scanPtr hfwdSrc).2.1
  cases hsc : h.cells src with
  | none => exact absurd hsc hsrcAlloc
  | some c =>
    have hstScan := hinv.hCopiedUnscanned src scanPtr c hfwdSrc (Nat.le_refl _) hsc
    unfold scanCell; rw [hstScan]; dsimp only
    obtain ⟨hinv', hext, hcov, hmap, _, hnextLe⟩ :=
      evacFields_preserves h hinv c.fields (fun b hb => hwf.hClosed src c b hsc hb)
    have hsb1 := hinv'.hScanBounds.1
    refine ⟨⟨⟨by omega, by dsimp only; omega⟩, hinv'.hConservation, hinv'.hFwdDom, hinv'.hFwdInj, hinv'.hFwdSurj,
            ?_, ?_, ?_, ?_, ?_⟩, hext⟩
    · intro a ha; dsimp only at ha ⊢; simp only [show a ≠ scanPtr by omega, ↓reduceIte]; exact hinv'.hFreshAbove a ha
    · intro a dst ca ha hdscan hca
      simp only [show dst ≠ scanPtr by omega, ↓reduceIte]
      exact hinv'.hCopiedUnscanned a dst ca ha (by omega) hca
    · intro a dst ca ha hdscan hca
      by_cases hdeq : dst = scanPtr
      · rcases hdeq with rfl
        have hsrcEq := hinv'.hFwdInj a src dst ha (hext src dst hfwdSrc)
        subst hsrcEq; rw [hsc] at hca; injection hca with hceq; subst hceq
        simp only [↓reduceIte]; exact ⟨hcov, by rw [hmap]⟩
      · simp only [hdeq, ↓reduceIte]
        exact hinv'.hCopiedScanned a dst ca ha (by omega) hca
    · intro a han halt hnot
      simp only [show a ≠ scanPtr by omega, ↓reduceIte]
      exact hinv'.hOldUntouched a han halt hnot
    · intro a han halt hscOld
      simp only [show a ≠ scanPtr by omega, ↓reduceIte]
      exact hinv'.hOldScanned a han halt hscOld

/-- `cheneyLoop` preserves `EvacInv` and terminates with `finalScanPtr = finalState.nextOld`. -/
theorem cheneyLoop_preserves_and_terminates (h : MinorHeap) (hwf : MinorHeapWF h)
    {scannedOld : Nat → Prop} :
    ∀ (fuel : Nat) (scanPtr : Nat) (st : EvacState),
      EvacInv h scanPtr scannedOld st →
      h.oldPtr + (h.nurseryEnd - h.nurseryStart) ≤ scanPtr + fuel →
      let res := cheneyLoop h fuel scanPtr st
      EvacInv h res.1 scannedOld res.2 ∧ FwdExtends st.fwd res.2.fwd ∧ res.1 = res.2.nextOld := by
  intro fuel
  induction fuel with
  | zero =>
    intro scanPtr st hinv hfuel
    unfold cheneyLoop; dsimp only
    have := hinv.hConservation; have := hinv.hScanBounds.2
    exact ⟨hinv, FwdExtends.refl _, by omega⟩
  | succ k ih =>
    intro scanPtr st hinv hfuel
    unfold cheneyLoop
    by_cases hlt : scanPtr < st.nextOld
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hinv1, hext1⟩ := cheneyStep_preserves h hwf hinv hlt
      obtain ⟨hinv2, hext2, hdone⟩ := ih (scanPtr + 1) (scanCell h st scanPtr) hinv1 (by omega)
      exact ⟨hinv2, hext1.trans hext2, hdone⟩
    · simp only [hlt, ↓reduceIte]
      have := hinv.hScanBounds.2
      exact ⟨hinv, FwdExtends.refl _, by omega⟩

/-- **Target 3 Headline Theorem (Cheney Minor GC Soundness & Graph Isomorphism):**
    Given any well-formed heap `h` (satisfying remembered-set completeness), after running
    stop-the-world Cheney minor evacuation (`runMinorGc h`), letting `φ` be the induced
    relocation map:
    1. Cheney scanning terminates completely (`finalScanPtr = finalNextOld`).
    2. Post-GC roots equal `h.roots.map φ`.
    3. No live reachable pointer in the post-GC heap points into the cleared nursery,
       and every reachable pointer resolves to a live allocated cell (zero dangling pointers).
    4. `φ` is injective on all pre-GC reachable addresses.
    5. Every pre-GC reachable cell is preserved isothermally at `φ a` (exact same non-pointer
       `payload`, exact same non-pointer field values, and pointer fields relocated by `φ`).
    6. Reachability commutes with `φ`: a cell `b` is reachable after minor GC iff `b = φ a`
       for some pre-GC reachable cell `a`. -/
theorem cheney_evac_preserves_reachability (h : MinorHeap) (hwf : MinorHeapWF h) :
    let res := runMinorGc h
    let φ := reloc h.nurseryStart h.nurseryEnd res.fwd
    res.finalScanPtr = res.finalNextOld ∧
    res.roots = h.roots.map φ ∧
    (∀ b, ReachableFrom res.cells res.roots b → ¬ h.inNursery b ∧ res.cells b ≠ none) ∧
    (∀ a₁ a₂, ReachableFrom h.cells h.roots a₁ → ReachableFrom h.cells h.roots a₂ →
      φ a₁ = φ a₂ → a₁ = a₂) ∧
    (∀ a c, ReachableFrom h.cells h.roots a → h.cells a = some c →
      res.cells (φ a) = some { payload := c.payload, fields := c.fields.map (mapField φ) }) ∧
    (∀ b, ReachableFrom res.cells res.roots b ↔ ∃ a, ReachableFrom h.cells h.roots a ∧ b = φ a) := by
  dsimp only [runMinorGc]
  have hinv0 := evacInv_init h hwf
  obtain ⟨hinv1, _, hcovRoots1, hroots1⟩ := evacRoots_preserves h hinv0 h.roots hwf.hRootsAlloc
  obtain ⟨hinv2, hext12⟩ := scanRemembered_preserves h hwf hinv1 h.remembered
  obtain ⟨hinv3, hext23, hdone⟩ :=
    cheneyLoop_preserves_and_terminates h hwf (h.nurseryEnd - h.nurseryStart) h.oldPtr
      (scanRemembered h (evacRoots h { cells := h.cells, fwd := fun _ => none, nextOld := h.oldPtr } h.roots).1 h.remembered)
      hinv2 (Nat.le_refl _)
  have hext13 : FwdExtends
      (evacRoots h { cells := h.cells, fwd := fun _ => none, nextOld := h.oldPtr } h.roots).1.fwd
      (cheneyLoop h (h.nurseryEnd - h.nurseryStart) h.oldPtr
        (scanRemembered h (evacRoots h { cells := h.cells, fwd := fun _ => none, nextOld := h.oldPtr } h.roots).1 h.remembered)).2.fwd :=
    hext12.trans hext23
  generalize hres3 : cheneyLoop h (h.nurseryEnd - h.nurseryStart) h.oldPtr
    (scanRemembered h (evacRoots h { cells := h.cells, fwd := fun _ => none, nextOld := h.oldPtr } h.roots).1 h.remembered) = res3 at hinv3 hext23 hdone hext13 ⊢
  generalize hres1 : evacRoots h { cells := h.cells, fwd := fun _ => none, nextOld := h.oldPtr } h.roots = res1 at hcovRoots1 hroots1 hext13 ⊢
  let φ := reloc h.nurseryStart h.nurseryEnd res3.2.fwd
  let postCells := clearNursery h res3.2.cells
  have hrootsEq : res1.2 = h.roots.map φ := by
    rw [hroots1]
    apply List.map_congr_left
    intro r hr
    exact (reloc_eq_of_fwdExtends hext13 (hcovRoots1 r hr)).symm
  have hReachAlloc : ∀ a, ReachableFrom h.cells h.roots a → h.cells a ≠ none := by
    intro a hreach
    induction hreach with
    | root hr => exact hwf.hRootsAlloc _ hr
    | step _ hc hf _ => exact hwf.hClosed _ _ _ hc hf
  have hReachFwd : ∀ a, ReachableFrom h.cells h.roots a → h.inNursery a →
      ∃ dst, res3.2.fwd a = some dst := by
    intro a hreach
    induction hreach with
    | root hr =>
      intro hn; obtain ⟨dst, hdst⟩ := hcovRoots1 _ hr hn; exact ⟨dst, hext13 _ dst hdst⟩
    | @step x y cx hx hcx hfy ih =>
      intro hyn
      by_cases hxn : h.inNursery x
      · obtain ⟨dst, hdst⟩ := ih hxn
        have hdlt : dst < res3.1 := by rw [hdone]; exact (hinv3.hFwdDom x dst hdst).2.2.2
        exact (hinv3.hCopiedScanned x dst cx hdst hdlt hcx).1 y hfy hyn
      · have hxRem := hwf.hRemComplete x cx y hxn hcx hfy hyn
        have hxLt := hwf.lt_oldPtr_of_alloc (by rw [hcx]; simp)
        have hxSc := hinv3.hOldScanned x hxn hxLt (Or.inl ⟨hxn, hxLt, hxRem⟩)
        rw [hcx] at hxSc; exact hxSc.1 y hfy hyn
  have hPhiNotNursery : ∀ a, ReachableFrom h.cells h.roots a → ¬ h.inNursery (φ a) := by
    intro a hreach; dsimp only [φ, reloc]
    by_cases hn : h.inNursery a
    · simp only [hn.1, hn.2, and_self, ↓reduceIte]
      obtain ⟨dst, hdst⟩ := hReachFwd a hreach hn; rw [hdst]; dsimp only
      have := (hinv3.hFwdDom a dst hdst).2.2.1; have := hwf.hOldAfterNursery
      intro hn'; have := hn'.2; omega
    · simp only [show ¬ (h.nurseryStart ≤ a ∧ a < h.nurseryEnd) from hn, ↓reduceIte]; exact hn
  have hIso : ∀ a c, ReachableFrom h.cells h.roots a → h.cells a = some c →
      postCells (φ a) = some { payload := c.payload, fields := c.fields.map (mapField φ) } := by
    intro a c hreach hac
    have hbFalse : h.isNursery (φ a) = false := by
      cases hb : h.isNursery (φ a)
      · rfl
      · exact absurd ((h.isNursery_iff _).mp hb) (hPhiNotNursery a hreach)
    dsimp only [postCells, clearNursery]; simp only [hbFalse, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : h.inNursery a
    · obtain ⟨dst, hdst⟩ := hReachFwd a hreach hn
      have hphiEq : φ a = dst := by dsimp [φ, reloc]; simp [hn.1, hn.2, hdst]
      rw [hphiEq]
      have hdlt : dst < res3.1 := by rw [hdone]; exact (hinv3.hFwdDom a dst hdst).2.2.2
      exact (hinv3.hCopiedScanned a dst c hdst hdlt hac).2
    · have hphiEq : φ a = a := by dsimp [φ, reloc]; simp [show ¬ (h.nurseryStart ≤ a ∧ a < h.nurseryEnd) from hn]
      rw [hphiEq]
      have haLt := hwf.lt_oldPtr_of_alloc (by rw [hac]; simp)
      by_cases hrem : a ∈ h.remembered
      · have hsc := hinv3.hOldScanned a hn haLt (Or.inl ⟨hn, haLt, hrem⟩)
        rw [hac] at hsc; exact hsc.2
      · have hunt : res3.2.cells a = h.cells a := by
          apply hinv3.hOldUntouched a hn haLt
          rintro (⟨_, _, hm⟩ | hf)
          · exact hrem hm
          · exact hf
        rw [hunt, hac]; congr 1
        cases c with
        | mk payload fields =>
          congr 1
          have hmapId : fields.map (mapField φ) = fields.map id := by
            apply List.map_congr_left
            intro fv hfv
            cases fv with
            | nonPtr v => rfl
            | ptr b =>
              simp only [mapField, id]; congr 1; dsimp [φ, reloc]
              have hbNotN : ¬ h.inNursery b := fun hbn =>
                hrem (hwf.hRemComplete a ⟨payload, fields⟩ b hn hac hfv hbn)
              simp [show ¬ (h.nurseryStart ≤ b ∧ b < h.nurseryEnd) from hbNotN]
          rw [hmapId, List.map_id]
  have hInj : ∀ a₁ a₂, ReachableFrom h.cells h.roots a₁ → ReachableFrom h.cells h.roots a₂ →
      φ a₁ = φ a₂ → a₁ = a₂ := by
    intro a₁ a₂ hr₁ hr₂ heq
    have ha₁Lt := hwf.lt_oldPtr_of_alloc (hReachAlloc a₁ hr₁)
    have ha₂Lt := hwf.lt_oldPtr_of_alloc (hReachAlloc a₂ hr₂)
    by_cases hn₁ : h.inNursery a₁ <;> by_cases hn₂ : h.inNursery a₂
    · obtain ⟨d₁, hd₁⟩ := hReachFwd a₁ hr₁ hn₁; obtain ⟨d₂, hd₂⟩ := hReachFwd a₂ hr₂ hn₂
      have hp₁ : φ a₁ = d₁ := by dsimp [φ, reloc]; simp [hn₁.1, hn₁.2, hd₁]
      have hp₂ : φ a₂ = d₂ := by dsimp [φ, reloc]; simp [hn₂.1, hn₂.2, hd₂]
      rw [hp₁, hp₂] at heq; subst heq; exact hinv3.hFwdInj a₁ a₂ d₁ hd₁ hd₂
    · obtain ⟨d₁, hd₁⟩ := hReachFwd a₁ hr₁ hn₁
      have hp₁ : φ a₁ = d₁ := by dsimp [φ, reloc]; simp [hn₁.1, hn₁.2, hd₁]
      have hp₂ : φ a₂ = a₂ := by dsimp [φ, reloc]; simp [show ¬ (h.nurseryStart ≤ a₂ ∧ a₂ < h.nurseryEnd) from hn₂]
      rw [hp₁, hp₂] at heq; have := (hinv3.hFwdDom a₁ d₁ hd₁).2.2.1; omega
    · obtain ⟨d₂, hd₂⟩ := hReachFwd a₂ hr₂ hn₂
      have hp₁ : φ a₁ = a₁ := by dsimp [φ, reloc]; simp [show ¬ (h.nurseryStart ≤ a₁ ∧ a₁ < h.nurseryEnd) from hn₁]
      have hp₂ : φ a₂ = d₂ := by dsimp [φ, reloc]; simp [hn₂.1, hn₂.2, hd₂]
      rw [hp₁, hp₂] at heq; have := (hinv3.hFwdDom a₂ d₂ hd₂).2.2.1; omega
    · have hp₁ : φ a₁ = a₁ := by dsimp [φ, reloc]; simp [show ¬ (h.nurseryStart ≤ a₁ ∧ a₁ < h.nurseryEnd) from hn₁]
      have hp₂ : φ a₂ = a₂ := by dsimp [φ, reloc]; simp [show ¬ (h.nurseryStart ≤ a₂ ∧ a₂ < h.nurseryEnd) from hn₂]
      rw [hp₁, hp₂] at heq; exact heq
  have hReachIff : ∀ b, ReachableFrom postCells res1.2 b ↔
      ∃ a, ReachableFrom h.cells h.roots a ∧ b = φ a := by
    intro b; constructor
    · intro hrb
      induction hrb with
      | root hr =>
        rw [hrootsEq, List.mem_map] at hr; obtain ⟨a, ha, rfl⟩ := hr
        exact ⟨a, ReachableFrom.root ha, rfl⟩
      | @step x y cy hx hcy hfy ih =>
        obtain ⟨a, hra, rfl⟩ := ih
        cases hac : h.cells a with
        | none => exact absurd hac (hReachAlloc a hra)
        | some ca =>
          rw [hIso a ca hra hac] at hcy; injection hcy with hcyEq; rw [← hcyEq] at hfy
          rw [List.mem_map] at hfy; obtain ⟨fv, hfv, hfeq⟩ := hfy
          cases fv with
          | nonPtr v => simp [mapField] at hfeq
          | ptr a' => simp only [mapField, FieldVal.ptr.injEq] at hfeq; exact ⟨a', ReachableFrom.step hra hac hfv, hfeq.symm⟩
    · rintro ⟨a, hra, rfl⟩
      induction hra with
      | root hr => apply ReachableFrom.root; rw [hrootsEq]; exact List.mem_map_of_mem hr
      | @step x y cx hx hcx hfy ih =>
        exact ReachableFrom.step ih (hIso x cx hx hcx) (List.mem_map.mpr ⟨.ptr y, hfy, rfl⟩)
  have hPostSafe : ∀ b, ReachableFrom postCells res1.2 b → ¬ h.inNursery b ∧ postCells b ≠ none := by
    intro b hrb; obtain ⟨a, hra, rfl⟩ := (hReachIff b).mp hrb
    refine ⟨hPhiNotNursery a hra, ?_⟩
    cases hac : h.cells a with
    | none => exact absurd hac (hReachAlloc a hra)
    | some ca => rw [hIso a ca hra hac]; simp
  exact ⟨hdone, hrootsEq, hPostSafe, hInj, hIso, hReachIff⟩

/-! ### Part 4: Unified Realm Byte-Cap Accounting Without Unsigned Overflow -/

/-- The six memory buckets charged against a realm's single unified `max_heap_bytes` cap
    (`Heap::charged_bytes` in `crates/ibex-heap/src/gc.rs`). -/
inductive BudgetBucket where
  | template | nursery | old | external | hostArena | aux
  deriving DecidableEq, Repr

/-- Exact 64-bit unsigned saturating addition (`usize::saturating_add` on 64-bit targets). -/
def saturatingAdd64 (a b : UInt64) : UInt64 :=
  if a + b < a then 0xffffffffffffffff else a + b

theorem saturatingAdd64_toNat (a b : UInt64) :
    (saturatingAdd64 a b).toNat = min (a.toNat + b.toNat) (UInt64.size - 1) := by
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have hmax : (0xffffffffffffffff : UInt64).toNat = UInt64.size - 1 := by decide
  have ha : a.toNat < UInt64.size := a.toBitVec.isLt
  have hb : b.toNat < UInt64.size := b.toBitVec.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % UInt64.size := UInt64.toNat_add a b
  unfold saturatingAdd64
  by_cases hwrap : a + b < a
  · simp only [hwrap, ↓reduceIte]
    have hlt : (a + b).toNat < a.toNat := hwrap
    have hge : UInt64.size ≤ a.toNat + b.toNat :=
      match Nat.lt_or_ge (a.toNat + b.toNat) UInt64.size with
      | .inr h => h
      | .inl hlt3 => by rw [Nat.mod_eq_of_lt hlt3] at hadd; omega
    rw [hmax]; omega
  · simp only [hwrap, ↓reduceIte]
    have hge : a.toNat ≤ (a + b).toNat := Nat.le_of_not_lt hwrap
    have hlt : a.toNat + b.toNat < UInt64.size :=
      match Nat.lt_or_ge (a.toNat + b.toNat) UInt64.size with
      | .inl h => h
      | .inr hge3 => by
        have hmod : (a.toNat + b.toNat) % UInt64.size = a.toNat + b.toNat - UInt64.size := by
          rw [Nat.mod_eq_sub_mod hge3, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hadd; omega
    rw [hadd, Nat.mod_eq_of_lt hlt]; omega

/-- Unified realm byte-accounting state. -/
structure BudgetState where
  template : UInt64
  nursery : UInt64
  old : UInt64
  external : UInt64
  hostArena : UInt64
  aux : UInt64
  maxHeapBytes : UInt64
  deriving DecidableEq, Repr

def BudgetState.chargedNat (b : BudgetState) : Nat :=
  b.template.toNat + b.nursery.toNat + b.old.toNat +
  b.external.toNat + b.hostArena.toNat + b.aux.toNat

def BudgetState.chargedU64 (b : BudgetState) : UInt64 :=
  b.template + b.nursery + b.old + b.external + b.hostArena + b.aux

def BudgetState.addBucket (b : BudgetState) (bucket : BudgetBucket) (delta : UInt64) : BudgetState :=
  match bucket with
  | .template  => { b with template  := b.template + delta }
  | .nursery   => { b with nursery   := b.nursery + delta }
  | .old       => { b with old       := b.old + delta }
  | .external  => { b with external  := b.external + delta }
  | .hostArena => { b with hostArena := b.hostArena + delta }
  | .aux       => { b with aux       := b.aux + delta }

/-- Checked allocation against the unified realm byte cap (`charge_aux` / `alloc_external`). -/
def BudgetState.tryCharge (b : BudgetState) (bucket : BudgetBucket) (delta : UInt64) : Option BudgetState :=
  if saturatingAdd64 b.chargedU64 delta > b.maxHeapBytes then none else some (b.addBucket bucket delta)

private theorem u64_sum6_toNat (a b c d e f : UInt64)
    (hlt : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat < UInt64.size) :
    (a + b + c + d + e + f).toNat =
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat := by
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have h1 : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h2 : (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have h3 : (a + b + c + d).toNat = a.toNat + b.toNat + c.toNat + d.toNat := by rw [UInt64.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
  have h4 : (a + b + c + d + e).toNat = a.toNat + b.toNat + c.toNat + d.toNat + e.toNat := by rw [UInt64.toNat_add, h3, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, h4, Nat.mod_eq_of_lt (by omega)]

private theorem addBucket_chargedNat (b : BudgetState) (bucket : BudgetBucket) (delta : UInt64)
    (hlt : b.chargedNat + delta.toNat < UInt64.size) :
    (b.addBucket bucket delta).chargedNat = b.chargedNat + delta.toNat := by
  have hsz : UInt64.size = 18446744073709551616 := rfl
  unfold BudgetState.chargedNat at hlt
  cases bucket <;>
  · unfold BudgetState.addBucket BudgetState.chargedNat; dsimp only
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- **Target 3 Unified Byte-Cap Theorem:**
    Whenever `maxHeapBytes < 2^64 - 1` and `chargedNat ≤ maxHeapBytes`:
    1. `chargedU64` equals the exact mathematical sum `chargedNat` with zero wraparound.
    2. Any allocation with `chargedNat + delta > maxHeapBytes` is rejected (`none`),
       even when `chargedNat + delta ≥ 2^64` (immune to unsigned overflow bypass).
    3. Any allocation within budget succeeds (`some b'`), increases `chargedNat` monotonically
       by exactly `delta` with zero unsigned overflow, and preserves `b'.chargedNat ≤ b'.maxHeapBytes`. -/
theorem unified_cap_monotone_no_overflow (b : BudgetState) (bucket : BudgetBucket) (delta : UInt64)
    (hCapSafe : b.maxHeapBytes < 0xffffffffffffffff)
    (hInv : b.chargedNat ≤ b.maxHeapBytes.toNat) :
    b.chargedU64.toNat = b.chargedNat ∧
    (b.chargedNat + delta.toNat > b.maxHeapBytes.toNat → b.tryCharge bucket delta = none) ∧
    (b.chargedNat + delta.toNat ≤ b.maxHeapBytes.toNat →
      ∃ b', b.tryCharge bucket delta = some b' ∧
        b'.chargedNat = b.chargedNat + delta.toNat ∧
        b'.chargedU64.toNat = b'.chargedNat ∧
        b.chargedNat ≤ b'.chargedNat ∧
        b'.chargedNat ≤ b'.maxHeapBytes.toNat) := by
  have hsz : UInt64.size = 18446744073709551616 := rfl
  have hMaxLt : b.maxHeapBytes.toNat < UInt64.size - 1 := by
    have h1 : b.maxHeapBytes.toNat < (0xffffffffffffffff : UInt64).toNat := hCapSafe
    have h2 : (0xffffffffffffffff : UInt64).toNat = UInt64.size - 1 := by decide
    omega
  have hSumEq : b.chargedU64.toNat = b.chargedNat :=
    u64_sum6_toNat b.template b.nursery b.old b.external b.hostArena b.aux
      (by unfold BudgetState.chargedNat at hInv; omega)
  have hSat : (saturatingAdd64 b.chargedU64 delta).toNat =
      min (b.chargedNat + delta.toNat) (UInt64.size - 1) := by
    rw [saturatingAdd64_toNat, hSumEq]
  refine ⟨hSumEq, ?_, ?_⟩
  · intro hover
    unfold BudgetState.tryCharge
    have hgt : b.maxHeapBytes < saturatingAdd64 b.chargedU64 delta := by
      change b.maxHeapBytes.toNat < (saturatingAdd64 b.chargedU64 delta).toNat
      rw [hSat]; omega
    simp [gt_iff_lt, hgt]
  · intro hok
    unfold BudgetState.tryCharge
    have hle : ¬ (b.maxHeapBytes < saturatingAdd64 b.chargedU64 delta) := by
      change ¬ (b.maxHeapBytes.toNat < (saturatingAdd64 b.chargedU64 delta).toNat)
      rw [hSat]; omega
    simp only [gt_iff_lt, hle, ↓reduceIte]
    have hnewNat := addBucket_chargedNat b bucket delta (by omega)
    have hnewLt : (b.addBucket bucket delta).chargedNat < UInt64.size := by omega
    have hnewSum : (b.addBucket bucket delta).chargedU64.toNat =
        (b.addBucket bucket delta).chargedNat :=
      u64_sum6_toNat _ _ _ _ _ _ hnewLt
    have hmaxSame : (b.addBucket bucket delta).maxHeapBytes = b.maxHeapBytes := by
      cases bucket <;> rfl
    exact ⟨b.addBucket bucket delta, rfl, hnewNat, hnewSum, by omega, by rw [hmaxSame, hnewNat]; exact hok⟩

/-! ### Part 5: Executable Sanity Checks (Non-Vacuity Witnesses) -/

def sampleLayout : CageLayout where
  templateEnd := 65536
  nurseryStart := 65536
  nurseryEnd := 65536 + 1048576
  cageEnd := 65536 + 1048576 + 8388608
  hTemplatePos := by decide
  hTemplateLeNursery := by decide
  hNurseryLeEnd := by decide
  hNurseryLeCage := by decide

theorem sample_write_barrier_checks :
    checkWriteBarrier sampleLayout (65536 + 1048576 + 64) (65536 + 128) = true ∧
    checkWriteBarrier sampleLayout 64 ((65536 + 256 : UInt32) ||| STAG_STRING) = true ∧
    checkWriteBarrier sampleLayout (65536 + 32) (65536 + 128) = false ∧
    checkWriteBarrier sampleLayout (65536 + 1048576 + 64) (65536 + 1048576 + 128) = false ∧
    checkWriteBarrier sampleLayout (65536 + 1048576 + 64) (((42 : UInt32) <<< 3) ||| STAG_SMI) = false := by
  decide

end IbexFormal.Gc
