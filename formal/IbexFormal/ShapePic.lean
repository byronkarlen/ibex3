/-
  Formal specification and machine-checked proofs for LLP 0002 Target 5:
  Immutable hidden-class (`Shape`) transition tree, monotonic `protoEpoch`
  invalidation, 4-entry polymorphic inline cache (`Pic4`), and full semantic
  equivalence between PIC fast paths and ECMAScript `ordinaryGet` / `ordinarySet`.

  Matches `crates/ibex-vm/src/shape.rs`, `crates/ibex-vm/src/object.rs`,
  `crates/ibex-vm/src/abi.rs`, and `crates/ibex-vm/src/dispatch.c`
  (`BODY_GET_BY_ID`, `BODY_PUT_BY_ID`).

  @ref LLP 0001#33-object-model-hidden-classes-and-inline-caches — hidden classes, proto_epoch, and 4-entry PIC equivalence
  @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 5
-/

namespace IbexFormal.ShapePic

/-! ### Part 1: Bit-Level `PicEntry.kind_epoch` Packing (`abi.rs` & `dispatch.c`) -/

def PIC_EMPTY_U32        : UInt32 := 0
def PIC_OWN_INLINE_U32   : UInt32 := 1
def PIC_OWN_OVERFLOW_U32 : UInt32 := 2
def PIC_PROTO_INLINE_U32 : UInt32 := 3
def PIC_ABSENT_U32       : UInt32 := 4
def PIC_ADD_INLINE_U32   : UInt32 := 5

/-- Exact match to `PicEntry::pack_kind_epoch` in `crates/ibex-vm/src/abi.rs`. -/
def packKindEpoch (kind epoch : UInt32) : UInt32 :=
  (kind &&& (0xff : UInt32)) ||| (epoch <<< 8)

/-- Exact match to `ke & 0xffu` in `crates/ibex-vm/src/dispatch.c`. -/
def unpackKind (ke : UInt32) : UInt32 := ke &&& (0xff : UInt32)

/-- Exact match to `ke >> 8` in `crates/ibex-vm/src/dispatch.c`. -/
def unpackEpoch (ke : UInt32) : UInt32 := ke >>> 8

/-- Low 8-bit PIC kind and upper 24-bit `proto_epoch` round-trip losslessly. -/
theorem packKindEpoch_roundtrip (kind epoch : UInt32)
    (hk : kind < 256) (he : epoch < ((1 : UInt32) <<< 24)) :
    unpackKind (packKindEpoch kind epoch) = kind ∧
    unpackEpoch (packKindEpoch kind epoch) = epoch := by
  have hkN : kind.toNat < 2 ^ 8 := hk
  have heN : epoch.toNat < 2 ^ 24 := by
    have h1 : epoch.toNat < ((1 : UInt32) <<< 24).toNat := he
    have hpow : ((1 : UInt32) <<< 24).toNat = 2 ^ 24 := by decide
    omega
  have hmaskLo : ∀ i, i < 8 → (255#32).getLsbD i = true := by
    intro i hlt
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmaskHi : ∀ i, 8 ≤ i → (255#32).getLsbD i = false := by
    intro i hge
    change Nat.testBit (255#32).toNat i = false
    have htoNat : (255#32).toNat = 255 := by decide
    rw [htoNat]
    exact Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      omega)
  have hkindHi : ∀ i, 8 ≤ i → kind.toBitVec.getLsbD i = false := by
    intro i hge
    change Nat.testBit kind.toNat i = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hkN (Nat.pow_le_pow_right (by omega) hge))
  have hepochHi : ∀ i, 24 ≤ i → epoch.toBitVec.getLsbD i = false := by
    intro i hge
    change Nat.testBit epoch.toNat i = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le heN (Nat.pow_le_pow_right (by omega) hge))
  constructor
  · apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold unpackKind packKindEpoch
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]
    change (((kind.toBitVec &&& (255#32)) ||| (epoch.toBitVec <<< (8 : Nat))) &&& (255#32)).getLsbD i =
      kind.toBitVec.getLsbD i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < 8
    · rw [hmaskLo i hlt]; simp [hlt]
    · have hge : 8 ≤ i := by omega
      rw [hmaskHi i hge, hkindHi i hge]; simp
  · apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold unpackEpoch packKindEpoch
    simp only [UInt32.toBitVec_shiftRight, UInt32.toBitVec_or, UInt32.toBitVec_and,
      UInt32.toBitVec_shiftLeft]
    change (((kind.toBitVec &&& (255#32)) ||| (epoch.toBitVec <<< (8 : Nat))) >>> (8 : Nat)).getLsbD i =
      epoch.toBitVec.getLsbD i
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < 24
    · have hbound : 8 + i < 32 := by omega
      have hge : 8 ≤ 8 + i := by omega
      have hnotLt : ¬ 8 + i < 8 := by omega
      have hsub : 8 + i - 8 = i := by omega
      rw [hmaskHi (8 + i) hge]
      simp [hbound, hnotLt, hsub]
    · have hge : 24 ≤ i := by omega
      have hnotBound : ¬ 8 + i < 32 := by omega
      rw [hmaskHi (8 + i) (by omega), hepochHi i hge]
      simp [hnotBound]

/-! ### Part 2: Immutable `Shape` Transition Tree (`crates/ibex-vm/src/shape.rs`) -/

/-- Dictionary fallback threshold matching `DICT_PROPERTY_THRESHOLD` in `shape.rs`. -/
def DICT_PROPERTY_THRESHOLD : Nat := 64

/-- Maximum prototype-chain walk depth matching `lookup_proto_chain` in `object.rs`. -/
def MAX_PROTO_DEPTH : Nat := 64

/-- Property attributes (`PROP_WRITABLE`, `PROP_ENUMERABLE`, `PROP_CONFIGURABLE`). -/
structure PropAttrs where
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving DecidableEq, Repr

def PROP_DEFAULT : PropAttrs :=
  { writable := true, enumerable := true, configurable := true }

def PROP_READONLY : PropAttrs :=
  { writable := false, enumerable := true, configurable := false }

/-- Property descriptor stored in a shape (`PropDesc` in `shape.rs`). -/
structure PropDesc where
  slot : Nat
  attrs : PropAttrs
  deriving DecidableEq, Repr

/-- Hidden-class flags (`SHAPE_FLAG_*` in `shape.rs`). -/
structure ShapeFlags where
  immutableProto : Bool
  frozen : Bool
  sealed : Bool
  isDict : Bool
  deriving DecidableEq, Repr

def ShapeFlags.empty : ShapeFlags :=
  { immutableProto := false, frozen := false, sealed := false, isDict := false }

/-- Immutable hidden-class node in the per-realm transition tree. -/
structure Shape where
  id : Nat
  parent : Option Nat
  key : Option Nat
  slot : Nat
  propCount : Nat
  attrs : PropAttrs
  flags : ShapeFlags
  inlineCap : Nat
  transitions : List (Nat × PropAttrs × Nat)
  deriving DecidableEq, Repr

/-- Realm-wide immutable shape table (`ShapeTable` in `shape.rs`).
    Index 0 = invalid/empty PIC sentinel; index 1 = root empty object shape. -/
structure ShapeTable where
  shapes : Array Shape
  deriving DecidableEq, Repr

def ShapeTable.empty (defaultInlineCap : Nat := 4) : ShapeTable :=
  let sentinel : Shape :=
    { id := 0, parent := none, key := none, slot := 0, propCount := 0,
      attrs := PROP_READONLY, flags := ShapeFlags.empty, inlineCap := 0, transitions := [] }
  let root : Shape :=
    { id := 1, parent := none, key := none, slot := 0, propCount := 0,
      attrs := PROP_READONLY, flags := ShapeFlags.empty, inlineCap := defaultInlineCap, transitions := [] }
  { shapes := #[sentinel, root] }

def ShapeTable.isFrozen (st : ShapeTable) (sid : Nat) : Bool :=
  if h : sid < st.shapes.size then (st.shapes[sid]).flags.frozen else false

def ShapeTable.isImmutableProto (st : ShapeTable) (sid : Nat) : Bool :=
  if h : sid < st.shapes.size then (st.shapes[sid]).flags.immutableProto else false

def ShapeTable.isDict (st : ShapeTable) (sid : Nat) : Bool :=
  if h : sid < st.shapes.size then (st.shapes[sid]).flags.isDict else false

def ShapeTable.inlineCapOf (st : ShapeTable) (sid : Nat) : Nat :=
  if h : sid < st.shapes.size then (st.shapes[sid]).inlineCap else 0

/-- Parent-chain property lookup bounded by `fuel` (`ShapeTable::lookup` in `shape.rs`). -/
def shapeLookupFuel (shapes : Array Shape) : Nat → Nat → Nat → Option PropDesc
  | 0, _, _ => none
  | fuel + 1, sid, k =>
    if h : sid < shapes.size then
      let sh := shapes[sid]
      if sh.key = some k then
        some { slot := sh.slot, attrs := sh.attrs }
      else
        match sh.parent with
        | some p => shapeLookupFuel shapes fuel p k
        | none => none
    else
      none

/-- Canonical property lookup on `ShapeTable` using fuel `sid + 1` (exact for acyclic trees). -/
def shapeLookup (st : ShapeTable) (sid : Nat) (k : Nat) : Option PropDesc :=
  shapeLookupFuel st.shapes (sid + 1) sid k

/-- Look up an existing `(key, attrs)` outgoing transition edge on `transitions`. -/
def findTransition : List (Nat × PropAttrs × Nat) → Nat → PropAttrs → Option Nat
  | [], _, _ => none
  | (k, a, child) :: rest, key, attrs =>
    if k = key ∧ a = attrs then some child else findTransition rest key attrs

/-- Transition from `parentId` by adding property `(key, attrs)` (`ShapeTable::transition_add`).
    Returns `some (st', childId, assignedSlot)` or `none` if dictionary mode / threshold reached. -/
def transitionAdd (st : ShapeTable) (parentId : Nat) (key : Nat) (attrs : PropAttrs) :
    Option (ShapeTable × Nat × Nat) :=
  if h : parentId < st.shapes.size then
    let parent := st.shapes[parentId]
    match findTransition parent.transitions key attrs with
    | some childId =>
      if hc : childId < st.shapes.size then
        some (st, childId, (st.shapes[childId]).slot)
      else
        none
    | none =>
      if parent.flags.isDict || parent.propCount ≥ DICT_PROPERTY_THRESHOLD then
        none
      else
        let newId := st.shapes.size
        let newSlot := parent.propCount
        let newShape : Shape :=
          { id := newId
            parent := some parentId
            key := some key
            slot := newSlot
            propCount := parent.propCount + 1
            attrs := attrs
            flags := parent.flags
            inlineCap := parent.inlineCap
            transitions := [] }
        let parent' : Shape :=
          { parent with transitions := (key, attrs, newId) :: parent.transitions }
        let shapes' := (st.shapes.set parentId parent' h).push newShape
        some ({ shapes := shapes' }, newId, newSlot)
  else
    none

/-- Derive a fresh shape with additional flags (used for `Object.freeze` / `lockdown_intrinsics`). -/
def deriveWithFlags (st : ShapeTable) (baseId : Nat) (extraFrozen extraImmProto : Bool) :
    ShapeTable × Nat :=
  if h : baseId < st.shapes.size then
    let base := st.shapes[baseId]
    let newId := st.shapes.size
    let newFlags : ShapeFlags :=
      { base.flags with
        frozen := base.flags.frozen || extraFrozen
        immutableProto := base.flags.immutableProto || extraImmProto }
    let derived : Shape :=
      { id := newId
        parent := some baseId
        key := none
        slot := base.slot
        propCount := base.propCount
        attrs := PROP_READONLY
        flags := newFlags
        inlineCap := base.inlineCap
        transitions := [] }
    ({ shapes := st.shapes.push derived }, newId)
  else
    (st, baseId)

/-- Shape-table well-formedness: acyclic strictly decreasing parent pointers, consistent
    transition edges, and inherited flags/inlineCap along every transition. -/
structure ShapeTableWF (st : ShapeTable) : Prop where
  hMinSize : 2 ≤ st.shapes.size
  hParentLt : ∀ (sid : Nat) (h : sid < st.shapes.size) (p : Nat),
    (st.shapes[sid]).parent = some p → p < sid
  hTransValid : ∀ (sid : Nat) (h : sid < st.shapes.size) (k : Nat) (a : PropAttrs) (c : Nat),
    findTransition (st.shapes[sid]).transitions k a = some c →
    ∃ (hc : c < st.shapes.size),
      (st.shapes[c]).parent = some sid ∧
      (st.shapes[c]).key = some k ∧
      (st.shapes[c]).slot = (st.shapes[sid]).propCount ∧
      (st.shapes[c]).propCount = (st.shapes[sid]).propCount + 1 ∧
      (st.shapes[c]).attrs = a ∧
      (st.shapes[c]).flags = (st.shapes[sid]).flags ∧
      (st.shapes[c]).inlineCap = (st.shapes[sid]).inlineCap

/-- Immutability relation between an earlier and a later `ShapeTable`:
    every existing shape's lookup-relevant metadata (`parent`, `key`, `slot`, `propCount`,
    `attrs`, `flags`, `inlineCap`) is permanently immutable, and existing transitions persist. -/
structure ShapeTableExtends (st₁ st₂ : ShapeTable) : Prop where
  hSize : st₁.shapes.size ≤ st₂.shapes.size
  hSameMeta : ∀ (sid : Nat) (h₁ : sid < st₁.shapes.size),
    let s₁ := st₁.shapes[sid]
    let s₂ := st₂.shapes[sid]'(Nat.lt_of_lt_of_le h₁ hSize)
    s₂.parent = s₁.parent ∧
    s₂.key = s₁.key ∧
    s₂.slot = s₁.slot ∧
    s₂.propCount = s₁.propCount ∧
    s₂.attrs = s₁.attrs ∧
    s₂.flags = s₁.flags ∧
    s₂.inlineCap = s₁.inlineCap
  hKeepTrans : ∀ (sid : Nat) (h₁ : sid < st₁.shapes.size) (k : Nat) (a : PropAttrs) (c : Nat),
    findTransition (st₁.shapes[sid]).transitions k a = some c →
    findTransition (st₂.shapes[sid]'(Nat.lt_of_lt_of_le h₁ hSize)).transitions k a = some c

theorem ShapeTableExtends.refl (st : ShapeTable) : ShapeTableExtends st st :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ h => h⟩

theorem ShapeTableExtends.trans {st₁ st₂ st₃ : ShapeTable}
    (h12 : ShapeTableExtends st₁ st₂) (h23 : ShapeTableExtends st₂ st₃) :
    ShapeTableExtends st₁ st₃ :=
  ⟨Nat.le_trans h12.hSize h23.hSize,
   fun sid h₁ => by
     have m1 := h12.hSameMeta sid h₁
     have m2 := h23.hSameMeta sid (Nat.lt_of_lt_of_le h₁ h12.hSize)
     exact ⟨m2.1.trans m1.1, m2.2.1.trans m1.2.1, m2.2.2.1.trans m1.2.2.1,
            m2.2.2.2.1.trans m1.2.2.2.1, m2.2.2.2.2.1.trans m1.2.2.2.2.1,
            m2.2.2.2.2.2.1.trans m1.2.2.2.2.2.1, m2.2.2.2.2.2.2.trans m1.2.2.2.2.2.2⟩,
   fun sid h₁ k a c ht =>
     h23.hKeepTrans sid (Nat.lt_of_lt_of_le h₁ h12.hSize) k a c (h12.hKeepTrans sid h₁ k a c ht)⟩

theorem shapeLookupFuel_irrel {st : ShapeTable} (hwf : ShapeTableWF st) :
    ∀ (f₁ f₂ sid k : Nat),
      sid < st.shapes.size → sid < f₁ → sid < f₂ →
      shapeLookupFuel st.shapes f₁ sid k = shapeLookupFuel st.shapes f₂ sid k := by
  intro f₁
  induction f₁ with
  | zero => intro _ sid _ _ hlt; omega
  | succ n₁ ih =>
    intro f₂ sid k hsid h1 h2
    cases f₂ with
    | zero => omega
    | succ n₂ =>
      unfold shapeLookupFuel
      simp only [hsid, ↓reduceDIte]
      split
      · rfl
      · cases hp : (st.shapes[sid]).parent with
        | none => rfl
        | some p =>
          have hplt : p < sid := hwf.hParentLt sid hsid p hp
          exact ih n₂ p k (Nat.lt_trans hplt hsid) (by omega) (by omega)

/-- Unfolding equation for `shapeLookup` on a well-formed acyclic shape table. -/
theorem shapeLookup_unfold {st : ShapeTable} (hwf : ShapeTableWF st)
    {sid : Nat} (hsid : sid < st.shapes.size) (k : Nat) :
    shapeLookup st sid k =
      if (st.shapes[sid]).key = some k then
        some { slot := (st.shapes[sid]).slot, attrs := (st.shapes[sid]).attrs }
      else
        match (st.shapes[sid]).parent with
        | some p => shapeLookup st p k
        | none => none := by
  unfold shapeLookup
  conv => lhs; unfold shapeLookupFuel
  simp only [hsid, ↓reduceDIte]
  split
  · rfl
  · cases hp : (st.shapes[sid]).parent with
    | none => rfl
    | some p =>
      have hplt := hwf.hParentLt sid hsid p hp
      exact shapeLookupFuel_irrel hwf sid (p + 1) p k (Nat.lt_trans hplt hsid) hplt (Nat.lt_succ_self p)

/-- Immutability of `shapeLookup` under any `ShapeTableExtends`. -/
theorem shapeLookup_preserved_of_extends {st₁ st₂ : ShapeTable}
    (hwf₁ : ShapeTableWF st₁) (hext : ShapeTableExtends st₁ st₂) :
    ∀ (fuel sid k : Nat),
      sid < st₁.shapes.size →
      shapeLookupFuel st₂.shapes fuel sid k = shapeLookupFuel st₁.shapes fuel sid k := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro sid k h₁
    have h₂ := Nat.lt_of_lt_of_le h₁ hext.hSize
    have hm := hext.hSameMeta sid h₁
    unfold shapeLookupFuel
    simp only [h₁, h₂, ↓reduceDIte, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.1]
    split
    · rfl
    · cases hp : (st₁.shapes[sid]).parent with
      | none => rfl
      | some p => exact ih p k (Nat.lt_trans (hwf₁.hParentLt sid h₁ p hp) h₁)

theorem shapeLookup_extends {st₁ st₂ : ShapeTable}
    (hwf₁ : ShapeTableWF st₁) (hext : ShapeTableExtends st₁ st₂)
    {sid : Nat} (h₁ : sid < st₁.shapes.size) (k : Nat) :
    shapeLookup st₂ sid k = shapeLookup st₁ sid k :=
  shapeLookup_preserved_of_extends hwf₁ hext (sid + 1) sid k h₁

theorem shapeFlags_extends {st₁ st₂ : ShapeTable} (hext : ShapeTableExtends st₁ st₂)
    {sid : Nat} (h₁ : sid < st₁.shapes.size) :
    st₂.isFrozen sid = st₁.isFrozen sid ∧
    st₂.isImmutableProto sid = st₁.isImmutableProto sid ∧
    st₂.isDict sid = st₁.isDict sid ∧
    st₂.inlineCapOf sid = st₁.inlineCapOf sid := by
  have h₂ := Nat.lt_of_lt_of_le h₁ hext.hSize
  have hm := hext.hSameMeta sid h₁
  unfold ShapeTable.isFrozen ShapeTable.isImmutableProto ShapeTable.isDict ShapeTable.inlineCapOf
  simp [h₁, h₂, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2]

/-- `transitionAdd` preserves `ShapeTableWF`, monotonically extends the shape table,
    installs the new key at the returned slot, and preserves all other properties. -/
theorem transitionAdd_sound {st st' : ShapeTable} (hwf : ShapeTableWF st)
    {parentId childId slot key : Nat} {attrs : PropAttrs}
    (hadd : transitionAdd st parentId key attrs = some (st', childId, slot)) :
    ShapeTableWF st' ∧
    ShapeTableExtends st st' ∧
    parentId < st.shapes.size ∧
    childId < st'.shapes.size ∧
    (∃ (hp' : parentId < st'.shapes.size),
      findTransition (st'.shapes[parentId]'hp').transitions key attrs = some childId) ∧
    shapeLookup st' childId key = some { slot := slot, attrs := attrs } ∧
    (∀ k', k' ≠ key → shapeLookup st' childId k' = shapeLookup st parentId k') := by
  unfold transitionAdd at hadd
  by_cases hp : parentId < st.shapes.size
  · simp only [hp, ↓reduceDIte] at hadd
    cases hft : findTransition (st.shapes[parentId]).transitions key attrs with
    | some c =>
      simp only [hft] at hadd
      by_cases hc : c < st.shapes.size
      · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hadd
        rcases hadd with ⟨rfl, rfl, rfl⟩
        obtain ⟨_, hcPar, hcKey, _, _, hcAttrs, _, _⟩ := hwf.hTransValid parentId hp key attrs c hft
        refine ⟨hwf, ShapeTableExtends.refl st, hp, hc, ⟨hp, hft⟩, ?_, ?_⟩
        · rw [shapeLookup_unfold hwf hc key]; simp [hcKey, hcAttrs]
        · intro k' hne
          rw [shapeLookup_unfold hwf hc k']
          have hkeyNe : (st.shapes[c]).key ≠ some k' := by
            rw [hcKey]; intro h; injection h with heq; exact hne heq.symm
          simp [hkeyNe, hcPar]
      · simp only [hc, ↓reduceDIte] at hadd; cases hadd
    | none =>
      simp only [hft] at hadd
      by_cases hblock : ((st.shapes[parentId]).flags.isDict ||
          decide ((st.shapes[parentId]).propCount ≥ DICT_PROPERTY_THRESHOLD)) = true
      · simp only [hblock, ↓reduceIte] at hadd; cases hadd
      · simp only [hblock, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hadd
        rcases hadd with ⟨rfl, rfl, rfl⟩
        let newId := st.shapes.size
        let parent := st.shapes[parentId]
        let newShape : Shape :=
          { id := newId, parent := some parentId, key := some key, slot := parent.propCount,
            propCount := parent.propCount + 1, attrs := attrs, flags := parent.flags,
            inlineCap := parent.inlineCap, transitions := [] }
        let parent' : Shape :=
          { parent with transitions := (key, attrs, newId) :: parent.transitions }
        let shapes' := (st.shapes.set parentId parent' hp).push newShape
        have hsz' : shapes'.size = st.shapes.size + 1 := by
          simp [shapes', Array.size_push, Array.size_set]
        have hgetOld : ∀ (i : Nat) (hi : i < st.shapes.size),
            shapes'[i]'(by omega) = if i = parentId then parent' else st.shapes[i] := by
          intro i hi
          have hltSet : i < (st.shapes.set parentId parent' hp).size := by simp [Array.size_set, hi]
          simp only [shapes', Array.getElem_push_lt hltSet]
          by_cases heq : i = parentId
          · subst heq; simp [Array.getElem_set_self]
          · have hne : parentId ≠ i := Ne.symm heq
            simp only [heq, ↓reduceIte]
            exact Array.getElem_set_ne hp hi hne
        have hgetNew : shapes'[newId]'(by omega) = newShape := by
          have hszSet : newId = (st.shapes.set parentId parent' hp).size := by simp [newId, Array.size_set]
          simp only [shapes', hszSet, Array.getElem_push_eq]
        have hext : ShapeTableExtends st { shapes := shapes' } := by
          refine ⟨by dsimp only; omega, ?_, ?_⟩
          · intro sid h₁; dsimp only; rw [hgetOld sid h₁]
            by_cases heq : sid = parentId
            · subst heq; simp [parent', parent]
            · simp [heq]
          · intro sid h₁ k a c ht; dsimp only; rw [hgetOld sid h₁]
            by_cases heq : sid = parentId
            · subst heq; simp only [↓reduceIte, parent', findTransition]
              by_cases hka : key = k ∧ attrs = a
              · rcases hka with ⟨rfl, rfl⟩; rw [hft] at ht; cases ht
              · simp [hka, parent, ht]
            · simp [heq, ht]
        have hwf' : ShapeTableWF { shapes := shapes' } := by
          refine ⟨by dsimp only; have := hwf.hMinSize; omega, ?_, ?_⟩
          · intro sid hsid p hpar; dsimp only at hsid hpar
            by_cases hlt : sid < st.shapes.size
            · rw [hgetOld sid hlt] at hpar
              by_cases heq : sid = parentId
              · subst heq; simp only [↓reduceIte, parent', parent] at hpar
                exact hwf.hParentLt sid hlt p hpar
              · simp only [heq, ↓reduceIte] at hpar
                exact hwf.hParentLt sid hlt p hpar
            · have hsidEq : sid = newId := by omega
              subst hsidEq; rw [hgetNew] at hpar
              simp only [newShape, Option.some.injEq] at hpar; subst hpar; exact hp
          · intro sid hsid k a c ht; dsimp only at hsid ht
            by_cases hlt : sid < st.shapes.size
            · rw [hgetOld sid hlt] at ht
              by_cases heq : sid = parentId
              · rcases heq with rfl
                simp only [↓reduceIte, parent', findTransition] at ht
                by_cases hka : key = k ∧ attrs = a
                · rcases hka with ⟨rfl, rfl⟩
                  simp only [and_self, ↓reduceIte, Option.some.injEq] at ht
                  subst ht
                  refine ⟨by dsimp only; omega, ?_⟩
                  dsimp only; rw [hgetNew, hgetOld sid hp]
                  simp [newShape, parent', parent]
                · simp only [hka, ↓reduceIte] at ht
                  obtain ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩ := hwf.hTransValid sid hp k a c ht
                  refine ⟨by dsimp only; omega, ?_⟩
                  have hmC := hext.hSameMeta c hc
                  have hmP := hext.hSameMeta sid hp
                  exact ⟨hmC.1.trans h1, hmC.2.1.trans h2, hmC.2.2.1.trans (h3.trans hmP.2.2.2.1.symm),
                         hmC.2.2.2.1.trans (h4.trans (congrArg (· + 1) hmP.2.2.2.1.symm)),
                         hmC.2.2.2.2.1.trans h5, hmC.2.2.2.2.2.1.trans (h6.trans hmP.2.2.2.2.2.1.symm),
                         hmC.2.2.2.2.2.2.trans (h7.trans hmP.2.2.2.2.2.2.symm)⟩
              · simp only [heq, ↓reduceIte] at ht
                obtain ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩ := hwf.hTransValid sid hlt k a c ht
                refine ⟨by dsimp only; omega, ?_⟩
                have hmC := hext.hSameMeta c hc
                have hmS := hext.hSameMeta sid hlt
                exact ⟨hmC.1.trans h1, hmC.2.1.trans h2, hmC.2.2.1.trans (h3.trans hmS.2.2.2.1.symm),
                       hmC.2.2.2.1.trans (h4.trans (congrArg (· + 1) hmS.2.2.2.1.symm)),
                       hmC.2.2.2.2.1.trans h5, hmC.2.2.2.2.2.1.trans (h6.trans hmS.2.2.2.2.2.1.symm),
                       hmC.2.2.2.2.2.2.trans (h7.trans hmS.2.2.2.2.2.2.symm)⟩
            · have hsidEq : sid = newId := by omega
              subst hsidEq; rw [hgetNew] at ht; simp [newShape, findTransition] at ht
        have hp' : parentId < shapes'.size := by omega
        have hftNew : findTransition (shapes'[parentId]'hp').transitions key attrs = some newId := by
          rw [hgetOld parentId hp]; simp [parent', findTransition]
        have hlookSelf : shapeLookup { shapes := shapes' } newId key = some { slot := parent.propCount, attrs := attrs } := by
          rw [shapeLookup_unfold hwf' (by dsimp only; omega) key]
          dsimp only; rw [hgetNew]; simp [newShape]
        have hlookOther : ∀ k', k' ≠ key → shapeLookup { shapes := shapes' } newId k' = shapeLookup st parentId k' := by
          intro k' hne
          rw [shapeLookup_unfold hwf' (by dsimp only; omega) k']
          dsimp only; rw [hgetNew]
          have hkeyNe : some key ≠ some k' := fun h => by injection h with heq; exact hne heq.symm
          simp only [newShape, hkeyNe, ↓reduceIte]
          exact shapeLookup_extends hwf hext hp k'
        have hnewLt : newId < shapes'.size := by omega
        exact ⟨hwf', hext, hp, hnewLt, ⟨hp', hftNew⟩, hlookSelf, hlookOther⟩
  · simp only [hp, ↓reduceDIte] at hadd; cases hadd

/-- `deriveWithFlags` preserves `ShapeTableWF` and extends the table monotonically. -/
theorem deriveWithFlags_extends {st : ShapeTable} (hwf : ShapeTableWF st)
    (baseId : Nat) (ef ei : Bool) :
    let res := deriveWithFlags st baseId ef ei
    ShapeTableWF res.1 ∧ ShapeTableExtends st res.1 := by
  unfold deriveWithFlags
  by_cases hb : baseId < st.shapes.size
  · simp only [hb, ↓reduceDIte]
    let base := st.shapes[baseId]
    let newId := st.shapes.size
    let derived : Shape :=
      { id := newId, parent := some baseId, key := none, slot := base.slot,
        propCount := base.propCount, attrs := PROP_READONLY,
        flags := { base.flags with frozen := base.flags.frozen || ef,
                                   immutableProto := base.flags.immutableProto || ei },
        inlineCap := base.inlineCap, transitions := [] }
    have hsz : (st.shapes.push derived).size = st.shapes.size + 1 := Array.size_push ..
    have hext : ShapeTableExtends st { shapes := st.shapes.push derived } := by
      refine ⟨by dsimp only; omega, ?_, ?_⟩
      · intro sid h₁; dsimp only; rw [Array.getElem_push_lt h₁]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro sid h₁ k a c ht; dsimp only; rw [Array.getElem_push_lt h₁]; exact ht
    have hwf' : ShapeTableWF { shapes := st.shapes.push derived } := by
      refine ⟨by dsimp only; have := hwf.hMinSize; omega, ?_, ?_⟩
      · intro sid hsid p hpar; dsimp only at hsid hpar
        by_cases hlt : sid < st.shapes.size
        · rw [Array.getElem_push_lt hlt] at hpar; exact hwf.hParentLt sid hlt p hpar
        · have heq : sid = st.shapes.size := by omega
          subst heq; rw [Array.getElem_push_eq] at hpar
          simp only [derived, Option.some.injEq] at hpar; subst hpar; exact hb
      · intro sid hsid k a c ht; dsimp only at hsid ht
        by_cases hlt : sid < st.shapes.size
        · rw [Array.getElem_push_lt hlt] at ht
          obtain ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩ := hwf.hTransValid sid hlt k a c ht
          refine ⟨by dsimp only; omega, ?_⟩
          dsimp only; rw [Array.getElem_push_lt hc, Array.getElem_push_lt hlt]
          exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
        · have heq : sid = st.shapes.size := by omega
          subst heq; rw [Array.getElem_push_eq] at ht; simp [derived, findTransition] at ht
    exact ⟨hwf', hext⟩
  · simp only [hb, ↓reduceDIte]
    exact ⟨hwf, ShapeTableExtends.refl st⟩

/-! ### Part 3: Heap Objects, `ordinaryGet`, `ordinarySet`, and `protoEpoch` Mutations -/

/-- Abstract JS register/slot value (`empty` models uninitialized `SmallValue::EMPTY`). -/
inductive Val where
  | empty
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | obj (id : Nat)
  deriving DecidableEq, Repr

/-- Exact match to `read_own_slot` empty-slot conversion in `object.rs`. -/
def unpackSlot (v : Val) : Val :=
  if v = .empty then .undef else v

/-- Heap object cell (`ObjectCell` in `crates/ibex-heap/src/cell.rs`). -/
structure HeapObj where
  shapeId : Nat
  proto : Option Nat
  inlineSlots : Array Val
  overflowSlots : Array Val
  deriving DecidableEq, Repr

def readInlineSlot (obj : HeapObj) (slot : Nat) : Val :=
  unpackSlot (obj.inlineSlots.getD slot .empty)

def readOverflowSlot (obj : HeapObj) (ovIdx : Nat) : Val :=
  unpackSlot (obj.overflowSlots.getD ovIdx .empty)

/-- Read an own slot handling both inline and overflow storage (`read_own_slot` in `object.rs`). -/
def readOwnSlot (obj : HeapObj) (inlineCap slot : Nat) : Val :=
  if slot < inlineCap then readInlineSlot obj slot else readOverflowSlot obj (slot - inlineCap)

def writeInlineSlot (obj : HeapObj) (slot : Nat) (v : Val) : HeapObj :=
  { obj with inlineSlots := obj.inlineSlots.set! slot v }

def writeOverflowSlot (obj : HeapObj) (ovIdx : Nat) (v : Val) : HeapObj :=
  let grown :=
    if ovIdx < obj.overflowSlots.size then obj.overflowSlots
    else obj.overflowSlots ++ Array.replicate (ovIdx + 1 - obj.overflowSlots.size) .empty
  { obj with overflowSlots := grown.set! ovIdx v }

def writeOwnSlot (obj : HeapObj) (inlineCap slot : Nat) (v : Val) : HeapObj :=
  if slot < inlineCap then writeInlineSlot obj slot v else writeOverflowSlot obj (slot - inlineCap) v

/-- Realm VM state combining the immutable shape table, object heap, and monotonic `protoEpoch`. -/
structure VmState where
  shapes : ShapeTable
  objs : Nat → Option HeapObj
  protoEpoch : Nat

/-- Prototype-chain walk bounded by `MAX_PROTO_DEPTH = 64` (`lookup_proto_chain` in `object.rs`). -/
def lookupProtoChain (vm : VmState) : Nat → Option Nat → Nat → Val
  | 0, _, _ => .undef
  | _, none, _ => .undef
  | fuel + 1, some pid, key =>
    match vm.objs pid with
    | none => .undef
    | some pobj =>
      match shapeLookup vm.shapes pobj.shapeId key with
      | some desc => readOwnSlot pobj (vm.shapes.inlineCapOf pobj.shapeId) desc.slot
      | none => lookupProtoChain vm fuel pobj.proto key

/-- Full ECMAScript `[[Get]]` on an ordinary object (`get_prop_with_ic` slow path in `object.rs`). -/
def ordinaryGet (vm : VmState) (oid : Nat) (key : Nat) : Val :=
  match vm.objs oid with
  | none => .undef
  | some obj =>
    match shapeLookup vm.shapes obj.shapeId key with
    | some desc => readOwnSlot obj (vm.shapes.inlineCapOf obj.shapeId) desc.slot
    | none => lookupProtoChain vm MAX_PROTO_DEPTH obj.proto key

inductive SetError where
  | noSuchObj
  | frozenOrImmutable
  | readOnly
  | dictOverflow
  deriving DecidableEq, Repr

/-- Full ECMAScript `[[Set]]` on an ordinary object (`put_prop_with_ic` slow path in `object.rs`).
    Enforces `frozen` / `immutable_prototype` and `PROP_WRITABLE`, and transitions shapes on add. -/
def ordinarySet (vm : VmState) (oid : Nat) (key : Nat) (v : Val) : Except SetError VmState :=
  match vm.objs oid with
  | none => .error .noSuchObj
  | some obj =>
    if vm.shapes.isFrozen obj.shapeId || vm.shapes.isImmutableProto obj.shapeId then
      .error .frozenOrImmutable
    else
      let icap := vm.shapes.inlineCapOf obj.shapeId
      match shapeLookup vm.shapes obj.shapeId key with
      | some desc =>
        if !desc.attrs.writable then
          .error .readOnly
        else
          let obj' := writeOwnSlot obj icap desc.slot v
          .ok { vm with objs := fun id => if id = oid then some obj' else vm.objs id }
      | none =>
        match transitionAdd vm.shapes obj.shapeId key PROP_DEFAULT with
        | none => .error .dictOverflow
        | some (shapes', newShapeId, slot) =>
          let obj' := { writeOwnSlot obj icap slot v with shapeId := newShapeId }
          .ok { vm with
            shapes := shapes'
            objs := fun id => if id = oid then some obj' else vm.objs id }

/-- Any prototype-affecting mutation (setting `__proto__`, writing/adding/deleting a property
    on a prototype object, or freezing a prototype) bumps `protoEpoch` strictly (`+ 1`). -/
inductive ProtoMutation : VmState → VmState → Prop where
  | setPrototypeOf (vm : VmState) (oid : Nat) (obj : HeapObj) (newProto : Option Nat)
      (hobj : vm.objs oid = some obj)
      (hmut : vm.shapes.isFrozen obj.shapeId = false ∧ vm.shapes.isImmutableProto obj.shapeId = false) :
      ProtoMutation vm
        { vm with
          objs := fun id => if id = oid then some { obj with proto := newProto } else vm.objs id
          protoEpoch := vm.protoEpoch + 1 }
  | mutateProtoProp (vm vm1 : VmState) (protoId : Nat) (key : Nat) (v : Val)
      (hset : ordinarySet vm protoId key v = .ok vm1) :
      ProtoMutation vm { vm1 with protoEpoch := vm.protoEpoch + 1 }
  | freezeObject (vm : VmState) (oid : Nat) (obj : HeapObj)
      (hobj : vm.objs oid = some obj) :
      ProtoMutation vm
        { shapes := (deriveWithFlags vm.shapes obj.shapeId true false).1
          objs := fun id =>
            if id = oid then some { obj with shapeId := (deriveWithFlags vm.shapes obj.shapeId true false).2 }
            else vm.objs id
          protoEpoch := vm.protoEpoch + 1 }

/-- Every prototype mutation strictly increments `protoEpoch` and extends the shape table monotonically. -/
theorem protoMutation_bumps_epoch {vm vm' : VmState} (hwf : ShapeTableWF vm.shapes)
    (hmut : ProtoMutation vm vm') :
    vm'.protoEpoch = vm.protoEpoch + 1 ∧
    ShapeTableWF vm'.shapes ∧
    ShapeTableExtends vm.shapes vm'.shapes := by
  cases hmut with
  | setPrototypeOf _ _ _ _ _ =>
    exact ⟨rfl, hwf, ShapeTableExtends.refl _⟩
  | mutateProtoProp vm1 protoId key v hset =>
    unfold ordinarySet at hset
    cases hobj : vm.objs protoId with
    | none => rw [hobj] at hset; cases hset
    | some obj =>
      rw [hobj] at hset
      by_cases hfrz : (vm.shapes.isFrozen obj.shapeId || vm.shapes.isImmutableProto obj.shapeId) = true
      · simp only [hfrz, ↓reduceIte] at hset; cases hset
      · simp only [hfrz, Bool.false_eq_true, ↓reduceIte] at hset
        cases hlook : shapeLookup vm.shapes obj.shapeId key with
        | some desc =>
          rw [hlook] at hset
          by_cases hw : (!desc.attrs.writable) = true
          · simp only [hw, ↓reduceIte] at hset; cases hset
          · simp only [hw, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hset
            subst hset
            exact ⟨rfl, hwf, ShapeTableExtends.refl _⟩
        | none =>
          rw [hlook] at hset
          cases htr : transitionAdd vm.shapes obj.shapeId key PROP_DEFAULT with
          | none => rw [htr] at hset; cases hset
          | some triple =>
            rcases triple with ⟨shapes', newShapeId, slot⟩
            rw [htr] at hset
            simp only [Except.ok.injEq] at hset
            subst hset
            obtain ⟨hwf', hext', _⟩ := transitionAdd_sound hwf htr
            exact ⟨rfl, hwf', hext'⟩
  | freezeObject oid obj hobj =>
    obtain ⟨hwf', hext'⟩ := deriveWithFlags_extends hwf obj.shapeId true false
    exact ⟨rfl, hwf', hext'⟩

/-! ### Part 4: 4-Entry Polymorphic Inline Cache (`Pic4`) & Fast Paths (`dispatch.c`) -/

/-- PIC entry kinds matching `PIC_*` constants in `abi.rs` and `dispatch_abi.h`. -/
inductive PicKind where
  | empty
  | ownInline
  | ownOverflow
  | protoInline
  | absent
  | addInline
  deriving DecidableEq, Repr

/-- Single polymorphic inline cache entry (`PicEntry` in `abi.rs`). -/
structure PicEntry where
  shapeId : Nat
  aux : Nat
  slot : Nat
  kind : PicKind
  epoch : Nat
  deriving DecidableEq, Repr

def PicEntry.emptyEntry : PicEntry :=
  { shapeId := 0, aux := 0, slot := 0, kind := .empty, epoch := 0 }

/-- 4-entry polymorphic inline cache (`Pic4` in `abi.rs`, 64 bytes = 1 cache line). -/
structure Pic4 where
  e0 : PicEntry
  e1 : PicEntry
  e2 : PicEntry
  e3 : PicEntry
  deriving DecidableEq, Repr

def Pic4.empty : Pic4 :=
  { e0 := .emptyEntry, e1 := .emptyEntry, e2 := .emptyEntry, e3 := .emptyEntry }

/-- Exact match to `insert_pic` in `crates/ibex-vm/src/object.rs`. -/
def Pic4.insert (p : Pic4) (entry : PicEntry) : Pic4 :=
  if p.e0.shapeId = entry.shapeId ∨ p.e0.shapeId = 0 then { p with e0 := entry }
  else if p.e1.shapeId = entry.shapeId ∨ p.e1.shapeId = 0 then { p with e1 := entry }
  else if p.e2.shapeId = entry.shapeId ∨ p.e2.shapeId = 0 then { p with e2 := entry }
  else if p.e3.shapeId = entry.shapeId ∨ p.e3.shapeId = 0 then { p with e3 := entry }
  else p

/-- Single-entry GET fast path matching `BODY_GET_BY_ID` in `crates/ibex-vm/src/dispatch.c`. -/
def picGetHit (vm : VmState) (oid : Nat) (e : PicEntry) : Option Val :=
  match vm.objs oid with
  | none => none
  | some obj =>
    if e.shapeId = obj.shapeId ∧ e.shapeId ≠ 0 then
      match e.kind with
      | .ownInline => some (readInlineSlot obj e.slot)
      | .ownOverflow => some (readOverflowSlot obj e.slot)
      | .protoInline =>
        if e.epoch = vm.protoEpoch then
          match vm.objs e.aux with
          | some holder => some (readInlineSlot holder e.slot)
          | none => none
        else none
      | .absent =>
        if e.epoch = vm.protoEpoch then some .undef else none
      | _ => none
    else
      none

/-- Full 4-entry GET PIC scan matching the `for (_k = 0; _k < 4; _k++)` loop in `BODY_GET_BY_ID`. -/
def pic4GetHit (vm : VmState) (oid : Nat) (p : Pic4) : Option Val :=
  match vm.objs oid with
  | none => none
  | some obj =>
    if p.e0.shapeId = obj.shapeId then picGetHit vm oid p.e0
    else if p.e1.shapeId = obj.shapeId then picGetHit vm oid p.e1
    else if p.e2.shapeId = obj.shapeId then picGetHit vm oid p.e2
    else if p.e3.shapeId = obj.shapeId then picGetHit vm oid p.e3
    else none

/-- Single-entry PUT fast path matching `BODY_PUT_BY_ID` in `crates/ibex-vm/src/dispatch.c`. -/
def picPutHit (vm : VmState) (oid : Nat) (v : Val) (e : PicEntry) : Option VmState :=
  match vm.objs oid with
  | none => none
  | some obj =>
    if e.shapeId = obj.shapeId ∧ e.shapeId ≠ 0 then
      match e.kind with
      | .ownInline =>
        let obj' := writeInlineSlot obj e.slot v
        some { vm with objs := fun id => if id = oid then some obj' else vm.objs id }
      | .addInline =>
        let obj' := { writeInlineSlot obj e.slot v with shapeId := e.aux }
        some { vm with objs := fun id => if id = oid then some obj' else vm.objs id }
      | _ => none
    else
      none

/-- Full 4-entry PUT PIC scan matching the `for (_k = 0; _k < 4; _k++)` loop in `BODY_PUT_BY_ID`. -/
def pic4PutHit (vm : VmState) (oid : Nat) (v : Val) (p : Pic4) : Option VmState :=
  match vm.objs oid with
  | none => none
  | some obj =>
    if p.e0.shapeId = obj.shapeId then picPutHit vm oid v p.e0
    else if p.e1.shapeId = obj.shapeId then picPutHit vm oid v p.e1
    else if p.e2.shapeId = obj.shapeId then picPutHit vm oid v p.e2
    else if p.e3.shapeId = obj.shapeId then picPutHit vm oid v p.e3
    else none

/-! ### Part 5: PIC Validity Invariants & Equivalence Proofs -/

/-- Validity invariant for a GET `PicEntry` installed at property site `key`. -/
def GetPicEntryValid (vm : VmState) (key : Nat) (e : PicEntry) : Prop :=
  e.epoch ≤ vm.protoEpoch ∧
  match e.kind with
  | .empty => True
  | .ownInline =>
    e.shapeId ≠ 0 ∧ e.shapeId < vm.shapes.shapes.size ∧
    ∃ desc, shapeLookup vm.shapes e.shapeId key = some desc ∧
      desc.slot = e.slot ∧ e.slot < vm.shapes.inlineCapOf e.shapeId
  | .ownOverflow =>
    e.shapeId ≠ 0 ∧ e.shapeId < vm.shapes.shapes.size ∧
    ∃ desc, shapeLookup vm.shapes e.shapeId key = some desc ∧
      vm.shapes.inlineCapOf e.shapeId ≤ desc.slot ∧
      e.slot = desc.slot - vm.shapes.inlineCapOf e.shapeId
  | .protoInline =>
    e.shapeId ≠ 0 ∧
    (e.epoch = vm.protoEpoch →
      shapeLookup vm.shapes e.shapeId key = none ∧
      ∀ oid obj, vm.objs oid = some obj → obj.shapeId = e.shapeId →
        ∃ holder desc,
          vm.objs e.aux = some holder ∧
          shapeLookup vm.shapes holder.shapeId key = some desc ∧
          desc.slot = e.slot ∧
          e.slot < vm.shapes.inlineCapOf holder.shapeId ∧
          lookupProtoChain vm MAX_PROTO_DEPTH obj.proto key = readInlineSlot holder e.slot)
  | .absent =>
    e.shapeId ≠ 0 ∧
    (e.epoch = vm.protoEpoch →
      shapeLookup vm.shapes e.shapeId key = none ∧
      ∀ oid obj, vm.objs oid = some obj → obj.shapeId = e.shapeId →
        lookupProtoChain vm MAX_PROTO_DEPTH obj.proto key = .undef)
  | .addInline => False

/-- Validity invariant for a PUT `PicEntry` installed at property site `key`. -/
def PutPicEntryValid (vm : VmState) (key : Nat) (e : PicEntry) : Prop :=
  match e.kind with
  | .empty => True
  | .ownInline =>
    e.shapeId ≠ 0 ∧ e.shapeId < vm.shapes.shapes.size ∧
    vm.shapes.isFrozen e.shapeId = false ∧
    vm.shapes.isImmutableProto e.shapeId = false ∧
    ∃ desc, shapeLookup vm.shapes e.shapeId key = some desc ∧
      desc.attrs.writable = true ∧
      desc.slot = e.slot ∧ e.slot < vm.shapes.inlineCapOf e.shapeId
  | .addInline =>
    e.shapeId ≠ 0 ∧ e.shapeId < vm.shapes.shapes.size ∧
    vm.shapes.isFrozen e.shapeId = false ∧
    vm.shapes.isImmutableProto e.shapeId = false ∧
    vm.shapes.isDict e.shapeId = false ∧
    shapeLookup vm.shapes e.shapeId key = none ∧
    e.slot < vm.shapes.inlineCapOf e.shapeId ∧
    transitionAdd vm.shapes e.shapeId key PROP_DEFAULT = some (vm.shapes, e.aux, e.slot)
  | _ => False

def GetPic4Valid (vm : VmState) (key : Nat) (p : Pic4) : Prop :=
  GetPicEntryValid vm key p.e0 ∧ GetPicEntryValid vm key p.e1 ∧
  GetPicEntryValid vm key p.e2 ∧ GetPicEntryValid vm key p.e3

def PutPic4Valid (vm : VmState) (key : Nat) (p : Pic4) : Prop :=
  PutPicEntryValid vm key p.e0 ∧ PutPicEntryValid vm key p.e1 ∧
  PutPicEntryValid vm key p.e2 ∧ PutPicEntryValid vm key p.e3

theorem Pic4.insert_preserves_getValid {vm : VmState} {key : Nat} {p : Pic4} {e : PicEntry}
    (hp : GetPic4Valid vm key p) (he : GetPicEntryValid vm key e) :
    GetPic4Valid vm key (p.insert e) := by
  unfold Pic4.insert GetPic4Valid at *
  split
  · exact ⟨he, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · split
    · exact ⟨hp.1, he, hp.2.2.1, hp.2.2.2⟩
    · split
      · exact ⟨hp.1, hp.2.1, he, hp.2.2.2⟩
      · split
        · exact ⟨hp.1, hp.2.1, hp.2.2.1, he⟩
        · exact hp

theorem Pic4.insert_preserves_putValid {vm : VmState} {key : Nat} {p : Pic4} {e : PicEntry}
    (hp : PutPic4Valid vm key p) (he : PutPicEntryValid vm key e) :
    PutPic4Valid vm key (p.insert e) := by
  unfold Pic4.insert PutPic4Valid at *
  split
  · exact ⟨he, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · split
    · exact ⟨hp.1, he, hp.2.2.1, hp.2.2.2⟩
    · split
      · exact ⟨hp.1, hp.2.1, he, hp.2.2.2⟩
      · split
        · exact ⟨hp.1, hp.2.1, hp.2.2.1, he⟩
        · exact hp

/-- Any prototype mutation preserves `GetPicEntryValid` (own entries remain valid by shape
    immutability, and proto/absent entries become safely stale via the bumped `protoEpoch`). -/
theorem protoMutation_preserves_getPicValid {vm vm' : VmState} {key : Nat} {e : PicEntry}
    (hwf : ShapeTableWF vm.shapes) (hmut : ProtoMutation vm vm')
    (hval : GetPicEntryValid vm key e) :
    GetPicEntryValid vm' key e := by
  obtain ⟨hepoch, _, hext⟩ := protoMutation_bumps_epoch hwf hmut
  obtain ⟨hele, hbody⟩ := hval
  refine ⟨by omega, ?_⟩
  cases hkind : e.kind with
  | empty => trivial
  | ownInline =>
    rw [hkind] at hbody
    obtain ⟨hne, hlt, desc, hlook, hslot, hcap⟩ := hbody
    have hfl := shapeFlags_extends hext hlt
    exact ⟨hne, Nat.lt_of_lt_of_le hlt hext.hSize, desc,
      by rw [shapeLookup_extends hwf hext hlt key]; exact hlook, hslot, by rw [hfl.2.2.2]; exact hcap⟩
  | ownOverflow =>
    rw [hkind] at hbody
    obtain ⟨hne, hlt, desc, hlook, hge, hslot⟩ := hbody
    have hfl := shapeFlags_extends hext hlt
    exact ⟨hne, Nat.lt_of_lt_of_le hlt hext.hSize, desc,
      by rw [shapeLookup_extends hwf hext hlt key]; exact hlook,
      by rw [hfl.2.2.2]; exact hge, by rw [hfl.2.2.2]; exact hslot⟩
  | protoInline =>
    rw [hkind] at hbody
    exact ⟨hbody.1, fun heq => by omega⟩
  | absent =>
    rw [hkind] at hbody
    exact ⟨hbody.1, fun heq => by omega⟩
  | addInline =>
    rw [hkind] at hbody; exact hbody

/-- **Target 5 Theorem 1 (`pic_own_inline_equiv`):**
    A `PIC_OWN_INLINE` hit yields the exact same `Val` as full `ordinaryGet`. -/
theorem pic_own_inline_equiv {vm : VmState} {oid key : Nat} {e : PicEntry} {val : Val}
    (hval : GetPicEntryValid vm key e)
    (hkind : e.kind = .ownInline)
    (hhit : picGetHit vm oid e = some val) :
    val = ordinaryGet vm oid key := by
  obtain ⟨_, hbody⟩ := hval
  rw [hkind] at hbody
  obtain ⟨_, _, desc, hlook, hslot, hcap⟩ := hbody
  unfold picGetHit at hhit
  cases hobj : vm.objs oid with
  | none => rw [hobj] at hhit; cases hhit
  | some obj =>
    rw [hobj] at hhit; dsimp only at hhit
    split at hhit
    · rename_i hsh
      rw [hkind] at hhit
      injection hhit with hveq
      rw [← hveq]
      unfold ordinaryGet
      rw [hobj]; dsimp only
      rw [← hsh.1, hlook]; dsimp only
      unfold readOwnSlot
      simp only [hslot, hcap, ↓reduceIte]
    · cases hhit

/-- Bonus (`pic_own_overflow_equiv`): a `PIC_OWN_OVERFLOW` hit also yields the exact same `Val`
    as full `ordinaryGet`. -/
theorem pic_own_overflow_equiv {vm : VmState} {oid key : Nat} {e : PicEntry} {val : Val}
    (hval : GetPicEntryValid vm key e)
    (hkind : e.kind = .ownOverflow)
    (hhit : picGetHit vm oid e = some val) :
    val = ordinaryGet vm oid key := by
  obtain ⟨_, hbody⟩ := hval
  rw [hkind] at hbody
  obtain ⟨_, _, desc, hlook, hge, hslot⟩ := hbody
  unfold picGetHit at hhit
  cases hobj : vm.objs oid with
  | none => rw [hobj] at hhit; cases hhit
  | some obj =>
    rw [hobj] at hhit; dsimp only at hhit
    split at hhit
    · rename_i hsh
      rw [hkind] at hhit
      injection hhit with hveq
      rw [← hveq]
      unfold ordinaryGet
      rw [hobj]; dsimp only
      rw [← hsh.1, hlook]; dsimp only
      unfold readOwnSlot
      have hnotLt : ¬ desc.slot < vm.shapes.inlineCapOf e.shapeId := Nat.not_lt.mpr hge
      simp only [hnotLt, ↓reduceIte, hslot]
    · cases hhit

/-- **Target 5 Theorem 2 (`pic_proto_inline_equiv`):**
    1. A `PIC_PROTO_INLINE` hit matching both `shapeId` and `protoEpoch` yields the exact
       same `Val` as full `ordinaryGet`.
    2. Any prototype mutation (`ProtoMutation vm vm'`) bumps `protoEpoch` so the cached
       `PIC_PROTO_INLINE` entry becomes stale (`e.epoch ≠ vm'.protoEpoch`) and never hits
       (`picGetHit vm' oid e = none`), while remaining safely valid in the cache table. -/
theorem pic_proto_inline_equiv {vm : VmState} {oid key : Nat} {e : PicEntry}
    (hwf : ShapeTableWF vm.shapes)
    (hval : GetPicEntryValid vm key e)
    (hkind : e.kind = .protoInline) :
    (∀ val, picGetHit vm oid e = some val → val = ordinaryGet vm oid key) ∧
    (∀ vm', ProtoMutation vm vm' →
      e.epoch ≠ vm'.protoEpoch ∧
      picGetHit vm' oid e = none ∧
      GetPicEntryValid vm' key e) := by
  constructor
  · intro val hhit
    obtain ⟨_, hbody⟩ := hval
    rw [hkind] at hbody
    unfold picGetHit at hhit
    cases hobj : vm.objs oid with
    | none => rw [hobj] at hhit; cases hhit
    | some obj =>
      rw [hobj] at hhit; dsimp only at hhit
      split at hhit
      · rename_i hsh
        rw [hkind] at hhit; dsimp only at hhit
        by_cases heq : e.epoch = vm.protoEpoch
        · simp only [heq, ↓reduceIte] at hhit
          obtain ⟨hnoOwn, hproto⟩ := hbody.2 heq
          obtain ⟨holder, _, hhold, _, _, _, hchain⟩ := hproto oid obj hobj hsh.1.symm
          rw [hhold] at hhit
          injection hhit with hveq
          rw [← hveq]
          unfold ordinaryGet
          rw [hobj]; dsimp only
          rw [← hsh.1, hnoOwn, hchain]
        · simp only [heq, ↓reduceIte] at hhit; cases hhit
      · cases hhit
  · intro vm' hmut
    obtain ⟨hepoch, _, _⟩ := protoMutation_bumps_epoch hwf hmut
    have hstale : e.epoch ≠ vm'.protoEpoch := by have := hval.1; omega
    have hmiss : picGetHit vm' oid e = none := by
      unfold picGetHit
      cases vm'.objs oid with
      | none => rfl
      | some obj =>
        dsimp only
        split
        · simp only [hkind]
        · rfl
    exact ⟨hstale, hmiss, protoMutation_preserves_getPicValid hwf hmut hval⟩

/-- **Target 5 Theorem 3 (`pic_absent_equiv`):**
    1. A `PIC_ABSENT` hit matching both `shapeId` and `protoEpoch` yields `Val.undef` and
       guarantees full `ordinaryGet` returns `Val.undef`.
    2. Any prototype mutation bumps `protoEpoch` so stale `PIC_ABSENT` entries never hit. -/
theorem pic_absent_equiv {vm : VmState} {oid key : Nat} {e : PicEntry}
    (hwf : ShapeTableWF vm.shapes)
    (hval : GetPicEntryValid vm key e)
    (hkind : e.kind = .absent) :
    (∀ val, picGetHit vm oid e = some val → val = .undef ∧ ordinaryGet vm oid key = .undef) ∧
    (∀ vm', ProtoMutation vm vm' →
      e.epoch ≠ vm'.protoEpoch ∧
      picGetHit vm' oid e = none ∧
      GetPicEntryValid vm' key e) := by
  constructor
  · intro val hhit
    obtain ⟨_, hbody⟩ := hval
    rw [hkind] at hbody
    unfold picGetHit at hhit
    cases hobj : vm.objs oid with
    | none => rw [hobj] at hhit; cases hhit
    | some obj =>
      rw [hobj] at hhit; dsimp only at hhit
      split at hhit
      · rename_i hsh
        rw [hkind] at hhit; dsimp only at hhit
        by_cases heq : e.epoch = vm.protoEpoch
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hhit
          obtain ⟨hnoOwn, hproto⟩ := hbody.2 heq
          refine ⟨hhit.symm, ?_⟩
          unfold ordinaryGet
          rw [hobj]; dsimp only
          rw [← hsh.1, hnoOwn]
          exact hproto oid obj hobj hsh.1.symm
        · simp only [heq, ↓reduceIte] at hhit; cases hhit
      · cases hhit
  · intro vm' hmut
    obtain ⟨hepoch, _, _⟩ := protoMutation_bumps_epoch hwf hmut
    have hstale : e.epoch ≠ vm'.protoEpoch := by have := hval.1; omega
    have hmiss : picGetHit vm' oid e = none := by
      unfold picGetHit
      cases vm'.objs oid with
      | none => rfl
      | some obj =>
        dsimp only
        split
        · simp only [hkind]
        · rfl
    exact ⟨hstale, hmiss, protoMutation_preserves_getPicValid hwf hmut hval⟩

/-- **Target 5 Theorem 4 (`pic_add_inline_equiv`):**
    1. A valid `PIC_ADD_INLINE` entry NEVER fires on a `frozen` or `immutablePrototype` receiver.
    2. Whenever a valid `PIC_ADD_INLINE` entry hits (`picPutHit vm oid v e = some vm'`),
       it transitions the receiver's shape to `e.aux` and writes inline slot `e.slot` with `v`
       identically to full `ordinarySet vm oid key v = .ok vm'`. -/
theorem pic_add_inline_equiv {vm : VmState} {oid key : Nat} {v : Val} {e : PicEntry}
    (hval : PutPicEntryValid vm key e)
    (hkind : e.kind = .addInline) :
    (∀ obj, vm.objs oid = some obj →
      (vm.shapes.isFrozen obj.shapeId = true ∨ vm.shapes.isImmutableProto obj.shapeId = true) →
      picPutHit vm oid v e = none) ∧
    (∀ vm', picPutHit vm oid v e = some vm' → ordinarySet vm oid key v = .ok vm') := by
  unfold PutPicEntryValid at hval
  rw [hkind] at hval
  obtain ⟨_, _, hnotFrz, hnotImm, _, hnoOwn, hcap, htrans⟩ := hval
  constructor
  · intro obj hobj hprot
    unfold picPutHit
    rw [hobj]; dsimp only
    split
    · rename_i hsh
      rw [← hsh.1] at hprot
      rcases hprot with hf | hi
      · rw [hnotFrz] at hf; cases hf
      · rw [hnotImm] at hi; cases hi
    · rfl
  · intro vm' hhit
    unfold picPutHit at hhit
    cases hobj : vm.objs oid with
    | none => rw [hobj] at hhit; cases hhit
    | some obj =>
      rw [hobj] at hhit; dsimp only at hhit
      split at hhit
      · rename_i hsh
        rw [hkind] at hhit
        injection hhit with hvmeq
        rw [← hvmeq]
        unfold ordinarySet
        rw [hobj]; dsimp only
        rw [← hsh.1]
        simp only [hnotFrz, hnotImm, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnoOwn, htrans]
        unfold writeOwnSlot
        simp only [hcap, ↓reduceIte]
      · cases hhit

/-- PUT fast path for `PIC_OWN_INLINE` is also identical to `ordinarySet` (and never fires on
    frozen, immutable-prototype, or read-only shapes). -/
theorem pic_put_own_inline_equiv {vm : VmState} {oid key : Nat} {v : Val} {e : PicEntry}
    (hval : PutPicEntryValid vm key e)
    (hkind : e.kind = .ownInline) :
    (∀ obj, vm.objs oid = some obj →
      (vm.shapes.isFrozen obj.shapeId = true ∨ vm.shapes.isImmutableProto obj.shapeId = true) →
      picPutHit vm oid v e = none) ∧
    (∀ vm', picPutHit vm oid v e = some vm' → ordinarySet vm oid key v = .ok vm') := by
  unfold PutPicEntryValid at hval
  rw [hkind] at hval
  obtain ⟨_, _, hnotFrz, hnotImm, desc, hlook, hwrit, hslot, hcap⟩ := hval
  constructor
  · intro obj hobj hprot
    unfold picPutHit; rw [hobj]; dsimp only
    split
    · rename_i hsh
      rw [← hsh.1] at hprot
      rcases hprot with hf | hi
      · rw [hnotFrz] at hf; cases hf
      · rw [hnotImm] at hi; cases hi
    · rfl
  · intro vm' hhit
    unfold picPutHit at hhit
    cases hobj : vm.objs oid with
    | none => rw [hobj] at hhit; cases hhit
    | some obj =>
      rw [hobj] at hhit; dsimp only at hhit
      split at hhit
      · rename_i hsh
        rw [hkind] at hhit
        injection hhit with hvmeq
        rw [← hvmeq]
        unfold ordinarySet
        rw [hobj]; dsimp only
        rw [← hsh.1]
        simp only [hnotFrz, hnotImm, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hlook,
          hwrit, Bool.not_true, hslot]
        unfold writeOwnSlot
        simp only [hcap, ↓reduceIte]
      · cases hhit

/-- Full 4-entry `Pic4` GET equivalence (`BODY_GET_BY_ID`): any hit in any of the 4 entries
    yields the exact same `Val` as `ordinaryGet`. -/
theorem pic4_get_equiv {vm : VmState} {oid key : Nat} {p : Pic4} {val : Val}
    (hwf : ShapeTableWF vm.shapes)
    (hval : GetPic4Valid vm key p)
    (hhit : pic4GetHit vm oid p = some val) :
    val = ordinaryGet vm oid key := by
  have hsingle : ∀ e, GetPicEntryValid vm key e → picGetHit vm oid e = some val →
      val = ordinaryGet vm oid key := by
    intro e he h
    cases hk : e.kind with
    | empty =>
      unfold picGetHit at h
      cases hobj : vm.objs oid with
      | none => rw [hobj] at h; cases h
      | some obj => rw [hobj] at h; dsimp only at h; by_cases hsh : e.shapeId = obj.shapeId ∧ e.shapeId ≠ 0 <;> simp [hsh, hk] at h
    | ownInline => exact pic_own_inline_equiv he hk h
    | ownOverflow => exact pic_own_overflow_equiv he hk h
    | protoInline => exact (pic_proto_inline_equiv hwf he hk).1 val h
    | absent =>
      have ⟨h1, h2⟩ := (pic_absent_equiv hwf he hk).1 val h
      rw [h1, h2]
    | addInline => exact False.elim (by unfold GetPicEntryValid at he; rw [hk] at he; exact he.2)
  unfold pic4GetHit at hhit
  cases hobj : vm.objs oid with
  | none => rw [hobj] at hhit; cases hhit
  | some obj =>
    rw [hobj] at hhit; dsimp only at hhit
    by_cases h0 : p.e0.shapeId = obj.shapeId
    · simp only [h0, ↓reduceIte] at hhit; exact hsingle p.e0 hval.1 hhit
    · simp only [h0, ↓reduceIte] at hhit
      by_cases h1 : p.e1.shapeId = obj.shapeId
      · simp only [h1, ↓reduceIte] at hhit; exact hsingle p.e1 hval.2.1 hhit
      · simp only [h1, ↓reduceIte] at hhit
        by_cases h2 : p.e2.shapeId = obj.shapeId
        · simp only [h2, ↓reduceIte] at hhit; exact hsingle p.e2 hval.2.2.1 hhit
        · simp only [h2, ↓reduceIte] at hhit
          by_cases h3 : p.e3.shapeId = obj.shapeId
          · simp only [h3, ↓reduceIte] at hhit; exact hsingle p.e3 hval.2.2.2 hhit
          · simp only [h3, ↓reduceIte] at hhit; cases hhit

/-- Full 4-entry `Pic4` PUT equivalence (`BODY_PUT_BY_ID`): any hit in any of the 4 entries
    produces the exact same VM state as `ordinarySet`. -/
theorem pic4_put_equiv {vm vm' : VmState} {oid key : Nat} {v : Val} {p : Pic4}
    (hval : PutPic4Valid vm key p)
    (hhit : pic4PutHit vm oid v p = some vm') :
    ordinarySet vm oid key v = .ok vm' := by
  have hsingle : ∀ e, PutPicEntryValid vm key e → picPutHit vm oid v e = some vm' →
      ordinarySet vm oid key v = .ok vm' := by
    intro e he h
    cases hk : e.kind with
    | empty =>
      unfold picPutHit at h
      cases hobj : vm.objs oid with
      | none => rw [hobj] at h; cases h
      | some obj => rw [hobj] at h; dsimp only at h; by_cases hsh : e.shapeId = obj.shapeId ∧ e.shapeId ≠ 0 <;> simp [hsh, hk] at h
    | ownInline => exact (pic_put_own_inline_equiv he hk).2 vm' h
    | addInline => exact (pic_add_inline_equiv he hk).2 vm' h
    | ownOverflow => exact False.elim (by unfold PutPicEntryValid at he; rw [hk] at he; exact he)
    | protoInline => exact False.elim (by unfold PutPicEntryValid at he; rw [hk] at he; exact he)
    | absent => exact False.elim (by unfold PutPicEntryValid at he; rw [hk] at he; exact he)
  unfold pic4PutHit at hhit
  cases hobj : vm.objs oid with
  | none => rw [hobj] at hhit; cases hhit
  | some obj =>
    rw [hobj] at hhit; dsimp only at hhit
    by_cases h0 : p.e0.shapeId = obj.shapeId
    · simp only [h0, ↓reduceIte] at hhit; exact hsingle p.e0 hval.1 hhit
    · simp only [h0, ↓reduceIte] at hhit
      by_cases h1 : p.e1.shapeId = obj.shapeId
      · simp only [h1, ↓reduceIte] at hhit; exact hsingle p.e1 hval.2.1 hhit
      · simp only [h1, ↓reduceIte] at hhit
        by_cases h2 : p.e2.shapeId = obj.shapeId
        · simp only [h2, ↓reduceIte] at hhit; exact hsingle p.e2 hval.2.2.1 hhit
        · simp only [h2, ↓reduceIte] at hhit
          by_cases h3 : p.e3.shapeId = obj.shapeId
          · simp only [h3, ↓reduceIte] at hhit; exact hsingle p.e3 hval.2.2.2 hhit
          · simp only [h3, ↓reduceIte] at hhit; cases hhit

/-! ### Part 6: Population Soundness (Slow Path Installs Only Valid PIC Entries) -/

/-- Hidden-class prototype pinning: objects sharing `shapeId` share the same prototype link. -/
def ShapeProtoPinned (vm : VmState) (sid : Nat) : Prop :=
  ∀ oid₁ oid₂ obj₁ obj₂,
    vm.objs oid₁ = some obj₁ → vm.objs oid₂ = some obj₂ →
    obj₁.shapeId = sid → obj₂.shapeId = sid →
    obj₁.proto = obj₂.proto

/-- Populating a `PIC_ADD_INLINE` entry on `ordinarySet` (matching `put_prop_with_ic` in `object.rs`)
    always produces a `PutPicEntryValid` entry (and is impossible on frozen/immutable shapes). -/
theorem populate_add_inline_valid {vm vm' : VmState} {obj : HeapObj}
    {key newShapeId slot : Nat}
    (hwf : ShapeTableWF vm.shapes)
    (hsid : obj.shapeId ≠ 0 ∧ obj.shapeId < vm.shapes.shapes.size)
    (hnotFrz : vm.shapes.isFrozen obj.shapeId = false)
    (hnotImm : vm.shapes.isImmutableProto obj.shapeId = false)
    (hnotDict : vm.shapes.isDict obj.shapeId = false)
    (hnoOwn : shapeLookup vm.shapes obj.shapeId key = none)
    (hadd : transitionAdd vm.shapes obj.shapeId key PROP_DEFAULT = some (vm'.shapes, newShapeId, slot))
    (hcap : slot < vm.shapes.inlineCapOf obj.shapeId) :
    PutPicEntryValid vm' key
      { shapeId := obj.shapeId, aux := newShapeId, slot := slot, kind := .addInline, epoch := 0 } := by
  obtain ⟨hwf', hext', _, hchildLt, ⟨hp', hftNew⟩, _, _⟩ := transitionAdd_sound hwf hadd
  have hfl := shapeFlags_extends hext' hsid.2
  have hslotEq : (vm'.shapes.shapes[newShapeId]'hchildLt).slot = slot := by
    obtain ⟨_, _, _, hslotP, _, _, _, _⟩ := hwf'.hTransValid obj.shapeId hp' key PROP_DEFAULT newShapeId hftNew
    unfold transitionAdd at hadd
    simp only [hsid.2, ↓reduceDIte] at hadd
    cases hft0 : findTransition (vm.shapes.shapes[obj.shapeId]'(hsid.2)).transitions key PROP_DEFAULT with
    | some c =>
      simp only [hft0] at hadd
      by_cases hc : c < vm.shapes.shapes.size
      · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hadd
        rcases hadd with ⟨hshEq, rfl, rfl⟩
        have hmC := hext'.hSameMeta c hc
        exact hmC.2.2.1
      · simp only [hc, ↓reduceDIte] at hadd; cases hadd
    | none =>
      simp only [hft0] at hadd
      by_cases hblk : ((vm.shapes.shapes[obj.shapeId]'(hsid.2)).flags.isDict ||
          decide ((vm.shapes.shapes[obj.shapeId]'(hsid.2)).propCount ≥ DICT_PROPERTY_THRESHOLD)) = true
      · simp only [hblk, ↓reduceIte] at hadd; cases hadd
      · simp only [hblk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hadd
        rcases hadd with ⟨_, rfl, rfl⟩
        have hmP := hext'.hSameMeta obj.shapeId hsid.2
        rw [hslotP, hmP.2.2.2.1]
  have htransIdem : transitionAdd vm'.shapes obj.shapeId key PROP_DEFAULT = some (vm'.shapes, newShapeId, slot) := by
    unfold transitionAdd
    simp only [hp', ↓reduceDIte, hftNew, hchildLt, hslotEq]
  exact ⟨hsid.1, hp',
    by rw [hfl.1]; exact hnotFrz,
    by rw [hfl.2.1]; exact hnotImm,
    by rw [hfl.2.2.1]; exact hnotDict,
    by rw [shapeLookup_extends hwf hext' hsid.2 key]; exact hnoOwn,
    by rw [hfl.2.2.2]; exact hcap,
    htransIdem⟩

/-- Populating a `PIC_ABSENT` entry on a prototype-pinned shape when `lookupProtoChain` returns
    `.undef` always produces a `GetPicEntryValid` entry at the current `vm.protoEpoch`. -/
theorem populate_absent_valid {vm : VmState} {oid : Nat} {obj : HeapObj} {key : Nat}
    (hobj : vm.objs oid = some obj)
    (hsid : obj.shapeId ≠ 0)
    (hpinned : ShapeProtoPinned vm obj.shapeId)
    (hnoOwn : shapeLookup vm.shapes obj.shapeId key = none)
    (hundef : lookupProtoChain vm MAX_PROTO_DEPTH obj.proto key = .undef) :
    GetPicEntryValid vm key
      { shapeId := obj.shapeId, aux := 0, slot := 0, kind := .absent, epoch := vm.protoEpoch } := by
  refine ⟨Nat.le_refl _, hsid, fun _ => ⟨hnoOwn, fun oid₂ obj₂ hobj₂ hsh₂ => ?_⟩⟩
  have hpEq := hpinned oid oid₂ obj obj₂ hobj hobj₂ rfl hsh₂
  rw [← hpEq]
  exact hundef

/-! ### Part 7: Executable Sanity Checks (Non-Vacuity Witnesses) -/

theorem sample_pic_encoding_checks :
    unpackKind (packKindEpoch PIC_PROTO_INLINE_U32 42) = PIC_PROTO_INLINE_U32 ∧
    unpackEpoch (packKindEpoch PIC_PROTO_INLINE_U32 42) = 42 ∧
    unpackKind (packKindEpoch PIC_ABSENT_U32 1000) = PIC_ABSENT_U32 ∧
    unpackEpoch (packKindEpoch PIC_ABSENT_U32 1000) = 1000 ∧
    unpackKind (packKindEpoch PIC_ADD_INLINE_U32 0) = PIC_ADD_INLINE_U32 := by
  decide

end IbexFormal.ShapePic
