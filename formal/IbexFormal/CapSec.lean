/-
  Formal specification and machine-checked proofs for LLP 0002 Target 4:
  Hardened Exact3 object/prototype model (`immutable_prototype` soundness)
  and `HostCap` capability unforgeability under pure JS execution (including
  indirect `eval` over capability-free `globalThis`).

  @ref LLP 0001#5-capability-security-invariants-phase-1 — immutable_prototype & HostCap
  @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 4
-/

namespace IbexFormal.CapSec

abbrev ObjId := Nat
abbrev PropKey := String
abbrev CapId := UInt32

/-- Abstract ibex3 JS value domain, including opaque unforgeable `HostCap` handles. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | sym (id : UInt32)
  | obj (id : ObjId)
  | hostCap (id : CapId)
  deriving DecidableEq, Repr

/-- Predicate recognizing a `HostCap` value. -/
def Val.isHostCap : Val → Bool
  | .hostCap _ => true
  | _ => false

/-- `v` only mentions `HostCap` IDs permitted by authority set `S`. -/
def Val.capAllowed (S : CapId → Prop) : Val → Prop
  | .hostCap id => S id
  | _ => True

theorem Val.capAllowed_of_not_hostCap {S : CapId → Prop} {v : Val}
    (h : v.isHostCap = false) : v.capAllowed S := by
  cases v <;> simp [Val.isHostCap, Val.capAllowed] at h ⊢

theorem Val.not_hostCap_iff_capAllowed_empty (v : Val) :
    v.isHostCap = false ↔ v.capAllowed (fun _ => False) := by
  cases v <;> simp [Val.isHostCap, Val.capAllowed]

/-! ### Part A: Hardened Exact3 Object & Prototype Model (`immutable_prototype`) -/

/-- ECMAScript data property descriptor. -/
structure PropDesc where
  value : Val
  writable : Bool
  configurable : Bool
  deriving DecidableEq, Repr

/-- Heap object with hardened `immutablePrototype` and `frozen` flags. -/
structure Obj where
  proto : Option ObjId
  props : PropKey → Option PropDesc
  elems : List Val
  extensible : Bool
  frozen : Bool
  immutablePrototype : Bool

/-- Update a single own property on an object. -/
def Obj.setOwnProp (o : Obj) (k : PropKey) (d : Option PropDesc) : Obj :=
  { o with props := fun k' => if k' = k then d else o.props k' }

/-- Well-formed object heap with monotonic allocation frontier `nextId`. -/
structure Heap where
  objs : ObjId → Option Obj
  nextId : ObjId
  fresh_above : ∀ id, nextId ≤ id → objs id = none

theorem Heap.lt_nextId_of_some (h : Heap) {id : ObjId} {o : Obj} (ho : h.objs id = some o) :
    id < h.nextId := by
  match Nat.lt_or_ge id h.nextId with
  | .inl hlt => exact hlt
  | .inr hge =>
    have hnone := h.fresh_above id hge
    rw [ho] at hnone
    cases hnone

/-- Non-dependent update of an existing object slot `< h.nextId` (preserving `fresh_above`). -/
def Heap.updateObj (h : Heap) (id : ObjId) (o : Obj) : Heap :=
  if hlt : id < h.nextId then
    { objs := fun id' => if id' = id then some o else h.objs id'
      nextId := h.nextId
      fresh_above := by
        intro id' hge
        have hne : id' ≠ id := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hge)
        simp [hne, h.fresh_above id' hge] }
  else
    h

theorem Heap.updateObj_self (h : Heap) {id : ObjId} {old : Obj} (o : Obj)
    (hold : h.objs id = some old) :
    (h.updateObj id o).objs id = some o := by
  have hlt := h.lt_nextId_of_some hold
  simp [Heap.updateObj, hlt]

theorem Heap.updateObj_other (h : Heap) {id id' : ObjId} (o : Obj) (hne : id' ≠ id) :
    (h.updateObj id o).objs id' = h.objs id' := by
  unfold Heap.updateObj
  split <;> simp [hne]

/-- Allocate a fresh object at `h.nextId` without disturbing any existing object. -/
def Heap.allocObj (h : Heap) (o : Obj) : ObjId × Heap :=
  (h.nextId,
    { objs := fun id' => if id' = h.nextId then some o else h.objs id'
      nextId := h.nextId + 1
      fresh_above := by
        intro id' hge
        have hne : id' ≠ h.nextId := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge)
        have hge' : h.nextId ≤ id' := Nat.le_trans (Nat.le_succ _) hge
        simp [hne, h.fresh_above id' hge'] })

/-- Prototype-chain property lookup (`[[Get]]`), fuel-bounded for totality. -/
def Heap.getProp (h : Heap) : Nat → ObjId → PropKey → Option Val
  | 0, _, _ => none
  | fuel + 1, id, k =>
    match h.objs id with
    | none => none
    | some o =>
      match o.props k with
      | some d => some d.value
      | none =>
        match o.proto with
        | none => some .undef
        | some pid => h.getProp fuel pid k

/-- Walk prototype chain starting at `cur` to find the first ancestor owning property `k`. -/
def Heap.findInheritedProp (h : Heap) : Nat → Option ObjId → PropKey → Option (Obj × PropDesc)
  | 0, _, _ => none
  | _, none, _ => none
  | fuel + 1, some pid, k =>
    match h.objs pid with
    | none => none
    | some po =>
      match po.props k with
      | some d => some (po, d)
      | none => h.findInheritedProp fuel po.proto k

/-- Check whether an inherited property blocks `[[Set]]` (ECMAScript `writable: false` on
    user-frozen prototypes, NEVER triggered by `immutablePrototype` built-in prototypes). -/
def Heap.blockedByUserProto (h : Heap) (fuel : Nat) (proto : Option ObjId) (k : PropKey) : Bool :=
  match h.findInheritedProp fuel proto k with
  | some (holder, d) => !holder.immutablePrototype && !d.writable
  | none => false

/-- Hardened override-safe `[[Set]]` (`OrdinarySet`):
    1. Rejects all direct writes on `immutablePrototype` or `frozen` receivers.
    2. Updates writable own properties directly on `receiver`.
    3. When `k` is inherited from an `immutablePrototype` ancestor, allows creating
       a shadowing own property on `receiver` (avoiding the ECMAScript override mistake)
       without modifying the prototype.
    4. Preserves standard ECMAScript `writable: false` rejection for non-`immutablePrototype`
       user-frozen ancestors. -/
def Heap.ordinarySet (h : Heap) (fuel : Nat) (receiver : ObjId) (k : PropKey) (v : Val) : Option Heap :=
  match h.objs receiver with
  | none => none
  | some r =>
    if r.immutablePrototype || r.frozen then
      none
    else
      match r.props k with
      | some d =>
        if d.writable then
          some (h.updateObj receiver (r.setOwnProp k (some { d with value := v })))
        else
          none
      | none =>
        if h.blockedByUserProto fuel r.proto k || !r.extensible then
          none
        else
          some (h.updateObj receiver
            (r.setOwnProp k (some { value := v, writable := true, configurable := true })))

/-- Direct `[[DefineOwnProperty]]` on `target`. Rejects `immutablePrototype` and `frozen`. -/
def Heap.defineOwnProp (h : Heap) (target : ObjId) (k : PropKey) (d : PropDesc) : Option Heap :=
  match h.objs target with
  | none => none
  | some o =>
    if o.immutablePrototype || o.frozen then
      none
    else
      match o.props k with
      | some prev =>
        if !prev.configurable then none
        else some (h.updateObj target (o.setOwnProp k (some d)))
      | none =>
        if !o.extensible then none
        else some (h.updateObj target (o.setOwnProp k (some d)))

/-- Direct `[[Delete]]` on `target`. Rejects `immutablePrototype` and `frozen`. -/
def Heap.deleteProp (h : Heap) (target : ObjId) (k : PropKey) : Option Heap :=
  match h.objs target with
  | none => none
  | some o =>
    if o.immutablePrototype || o.frozen then
      none
    else
      match o.props k with
      | some prev =>
        if !prev.configurable then none
        else some (h.updateObj target (o.setOwnProp k none))
      | none => some h

/-- Direct `[[SetPrototypeOf]]` on `target`. Rejects `immutablePrototype`, `frozen`, or non-extensible. -/
def Heap.setPrototypeOf (h : Heap) (target : ObjId) (newProto : Option ObjId) : Option Heap :=
  match h.objs target with
  | none => none
  | some o =>
    if o.immutablePrototype || o.frozen || !o.extensible then
      none
    else
      some (h.updateObj target { o with proto := newProto })

/-- Direct indexed element write on `target`. Rejects `immutablePrototype` and `frozen`. -/
def Heap.setElem (h : Heap) (target : ObjId) (idx : Nat) (v : Val) : Option Heap :=
  match h.objs target with
  | none => none
  | some o =>
    if o.immutablePrototype || o.frozen then
      none
    else
      some (h.updateObj target { o with elems := o.elems.set idx v })

/-- Direct `Array.prototype.push`-style append on `target`. Rejects `immutablePrototype`, `frozen`, or non-extensible. -/
def Heap.arrayPush (h : Heap) (target : ObjId) (v : Val) : Option Heap :=
  match h.objs target with
  | none => none
  | some o =>
    if o.immutablePrototype || o.frozen || !o.extensible then
      none
    else
      some (h.updateObj target { o with elems := o.elems ++ [v] })

/-- Allocate a fresh ordinary mutable object with optional prototype `proto`. -/
def Heap.newObject (h : Heap) (proto : Option ObjId) : ObjId × Heap :=
  h.allocObj
    { proto := proto
      props := fun _ => none
      elems := []
      extensible := true
      frozen := false
      immutablePrototype := false }

/-- Allocate a fresh ordinary mutable array with initial elements `elems`. -/
def Heap.newArray (h : Heap) (proto : Option ObjId) (elems : List Val) : ObjId × Heap :=
  h.allocObj
    { proto := proto
      props := fun _ => none
      elems := elems
      extensible := true
      frozen := false
      immutablePrototype := false }

/-! ### Theorems for Part A (`immutable_prototype` soundness) -/

/-- Every direct mutation against an `immutable_prototype` object is rejected. -/
theorem immutable_proto_rejects_direct_mutations
    (h : Heap) (p : ObjId) (po : Obj)
    (hp : h.objs p = some po) (himm : po.immutablePrototype = true)
    (fuel : Nat) (k : PropKey) (v : Val) (d : PropDesc)
    (newProto : Option ObjId) (idx : Nat) :
    h.ordinarySet fuel p k v = none ∧
    h.defineOwnProp p k d = none ∧
    h.deleteProp p k = none ∧
    h.setPrototypeOf p newProto = none ∧
    h.setElem p idx v = none ∧
    h.arrayPush p v = none := by
  simp [Heap.ordinarySet, Heap.defineOwnProp, Heap.deleteProp,
    Heap.setPrototypeOf, Heap.setElem, Heap.arrayPush, hp, himm]

/-- Override-safe shadowing theorem (owned immutable-prototype property):
    `[[Set]]` on a derived extensible object whose `immutable_prototype` ancestor owns
    property `k` (even with `writable := false, configurable := false`, avoiding the
    ECMAScript override mistake) **succeeds**, installs an own shadowing property with
    value `v` on `derived`, and leaves `protoId` completely unmodified. -/
theorem derived_set_shadows_immutable_proto
    (h : Heap) (protoId derived : ObjId) (protoObj dObj : Obj)
    (k : PropKey) (d : PropDesc) (v : Val) (fuel : Nat)
    (hne : derived ≠ protoId)
    (hproto : h.objs protoId = some protoObj)
    (himm : protoObj.immutablePrototype = true)
    (hown : protoObj.props k = some d)
    (hder : h.objs derived = some dObj)
    (hlink : dObj.proto = some protoId)
    (hnoOwn : dObj.props k = none)
    (hext : dObj.extensible = true)
    (hnotFrozen : dObj.frozen = false)
    (hnotImm : dObj.immutablePrototype = false) :
    ∃ h',
      h.ordinarySet (fuel + 1) derived k v = some h' ∧
      h'.getProp 1 derived k = some v ∧
      h'.objs protoId = some protoObj ∧
      h'.getProp 1 protoId k = h.getProp 1 protoId k := by
  let desc : PropDesc := { value := v, writable := true, configurable := true }
  let dObj' := dObj.setOwnProp k (some desc)
  let h' := h.updateObj derived dObj'
  refine ⟨h', ?_, ?_, ?_, ?_⟩
  · simp [Heap.ordinarySet, Heap.blockedByUserProto, Heap.findInheritedProp,
      hder, hnotImm, hnotFrozen, hnoOwn, hlink, hproto, hown, himm, hext, h', dObj', desc]
  · have hself := h.updateObj_self dObj' hder
    dsimp only [Heap.getProp, h']
    rw [hself]
    simp [dObj', Obj.setOwnProp, desc]
  · have hoth := h.updateObj_other dObj' hne.symm
    simp [h', hoth, hproto]
  · have hoth := h.updateObj_other dObj' hne.symm
    simp [Heap.getProp, h', hoth]

/-- Override-safe shadowing also holds when `protoId` is the root `immutable_prototype`
    (e.g., `Object.prototype` with `proto = none`), whether or not `protoId` owns `k`. -/
theorem derived_set_new_prop_on_root_immutable_proto
    (h : Heap) (protoId derived : ObjId) (protoObj dObj : Obj)
    (k : PropKey) (v : Val) (fuel : Nat)
    (hne : derived ≠ protoId)
    (hproto : h.objs protoId = some protoObj)
    (himm : protoObj.immutablePrototype = true)
    (hroot : protoObj.proto = none)
    (hder : h.objs derived = some dObj)
    (hlink : dObj.proto = some protoId)
    (hnoOwn : dObj.props k = none)
    (hext : dObj.extensible = true)
    (hnotFrozen : dObj.frozen = false)
    (hnotImm : dObj.immutablePrototype = false) :
    ∃ h',
      h.ordinarySet (fuel + 1) derived k v = some h' ∧
      h'.getProp 1 derived k = some v ∧
      h'.objs protoId = some protoObj ∧
      h'.getProp 1 protoId k = h.getProp 1 protoId k := by
  let desc : PropDesc := { value := v, writable := true, configurable := true }
  let dObj' := dObj.setOwnProp k (some desc)
  let h' := h.updateObj derived dObj'
  refine ⟨h', ?_, ?_, ?_, ?_⟩
  · cases hown : protoObj.props k with
    | some d =>
      simp [Heap.ordinarySet, Heap.blockedByUserProto, Heap.findInheritedProp,
        hder, hnotImm, hnotFrozen, hnoOwn, hlink, hproto, hown, himm, hext, h', dObj', desc]
    | none =>
      cases fuel <;>
        simp [Heap.ordinarySet, Heap.blockedByUserProto, Heap.findInheritedProp,
          hder, hnotImm, hnotFrozen, hnoOwn, hlink, hproto, hown, hroot, hext, h', dObj', desc]
  · have hself := h.updateObj_self dObj' hder
    dsimp only [Heap.getProp, h']
    rw [hself]
    simp [dObj', Obj.setOwnProp, desc]
  · have hoth := h.updateObj_other dObj' hne.symm
    simp [h', hoth, hproto]
  · have hoth := h.updateObj_other dObj' hne.symm
    simp [Heap.getProp, h', hoth]

/-- Invariant: no object with `immutablePrototype = true` in `h` is modified in `h'`. -/
def ImmutableProtosPreserved (h h' : Heap) : Prop :=
  ∀ p po, h.objs p = some po → po.immutablePrototype = true → h'.objs p = some po

theorem ImmutableProtosPreserved.refl (h : Heap) : ImmutableProtosPreserved h h :=
  fun _ _ hp _ => hp

theorem ImmutableProtosPreserved.trans {h₁ h₂ h₃ : Heap}
    (h12 : ImmutableProtosPreserved h₁ h₂) (h23 : ImmutableProtosPreserved h₂ h₃) :
    ImmutableProtosPreserved h₁ h₃ :=
  fun p po hp himm => h23 p po (h12 p po hp himm) himm

theorem updateObj_preserves_immutable_protos (h : Heap) (target : ObjId) (o' : Obj)
    (old : Obj) (htgt : h.objs target = some old) (hnotImm : old.immutablePrototype = false) :
    ImmutableProtosPreserved h (h.updateObj target o') := by
  intro p po hp himm
  by_cases heq : p = target
  · subst heq
    rw [htgt] at hp
    injection hp with hEqObj
    subst hEqObj
    rw [hnotImm] at himm
    cases himm
  · rw [h.updateObj_other o' heq, hp]

theorem allocObj_preserves_immutable_protos (h : Heap) (o : Obj) :
    ImmutableProtosPreserved h (h.allocObj o).2 := by
  intro p po hp _
  have hlt := h.lt_nextId_of_some hp
  have hne : p ≠ h.nextId := Nat.ne_of_lt hlt
  simp [Heap.allocObj, hne, hp]

theorem ordinarySet_preserves_immutable_protos {h h' : Heap} {fuel receiver k v}
    (hs : h.ordinarySet fuel receiver k v = some h') :
    ImmutableProtosPreserved h h' := by
  unfold Heap.ordinarySet at hs
  cases hrec : h.objs receiver with
  | none => simp [hrec] at hs
  | some r =>
    simp only [hrec] at hs
    by_cases hflag : (r.immutablePrototype || r.frozen) = true
    · simp [hflag] at hs
    · have hnotImm : r.immutablePrototype = false := by
        cases h1 : r.immutablePrototype <;> simp_all
      simp only [hflag] at hs
      cases hpk : r.props k with
      | some d =>
        simp only [hpk] at hs
        by_cases hw : d.writable = true
        · simp [hw] at hs
          subst hs
          exact updateObj_preserves_immutable_protos h receiver _ r hrec hnotImm
        · simp [hw] at hs
      | none =>
        simp only [hpk] at hs
        by_cases hblk : (h.blockedByUserProto fuel r.proto k || !r.extensible) = true
        · simp [hblk] at hs
        · simp [hblk] at hs
          subst hs
          exact updateObj_preserves_immutable_protos h receiver _ r hrec hnotImm

theorem defineOwnProp_preserves_immutable_protos {h h' : Heap} {target k d}
    (hs : h.defineOwnProp target k d = some h') :
    ImmutableProtosPreserved h h' := by
  unfold Heap.defineOwnProp at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : (o.immutablePrototype || o.frozen) = true
    · simp [hflag] at hs
    · have hnotImm : o.immutablePrototype = false := by
        cases h1 : o.immutablePrototype <;> simp_all
      simp only [hflag] at hs
      cases hpk : o.props k with
      | some prev =>
        simp only [hpk] at hs
        by_cases hc : (!prev.configurable) = true
        · simp [hc] at hs
        · simp [hc] at hs
          subst hs
          exact updateObj_preserves_immutable_protos h target _ o htgt hnotImm
      | none =>
        simp only [hpk] at hs
        by_cases he : (!o.extensible) = true
        · simp [he] at hs
        · simp [he] at hs
          subst hs
          exact updateObj_preserves_immutable_protos h target _ o htgt hnotImm

theorem deleteProp_preserves_immutable_protos {h h' : Heap} {target k}
    (hs : h.deleteProp target k = some h') :
    ImmutableProtosPreserved h h' := by
  unfold Heap.deleteProp at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : (o.immutablePrototype || o.frozen) = true
    · simp [hflag] at hs
    · have hnotImm : o.immutablePrototype = false := by
        cases h1 : o.immutablePrototype <;> simp_all
      simp only [hflag] at hs
      cases hpk : o.props k with
      | some prev =>
        simp only [hpk] at hs
        by_cases hc : (!prev.configurable) = true
        · simp [hc] at hs
        · simp [hc] at hs
          subst hs
          exact updateObj_preserves_immutable_protos h target _ o htgt hnotImm
      | none =>
        simp [hpk] at hs
        subst hs
        exact ImmutableProtosPreserved.refl h

theorem setPrototypeOf_preserves_immutable_protos {h h' : Heap} {target newProto}
    (hs : h.setPrototypeOf target newProto = some h') :
    ImmutableProtosPreserved h h' := by
  unfold Heap.setPrototypeOf at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : ((o.immutablePrototype || o.frozen) || !o.extensible) = true
    · simp [hflag] at hs
    · have hnotImm : o.immutablePrototype = false := by
        cases h1 : o.immutablePrototype <;> simp_all
      simp [hflag] at hs
      subst hs
      exact updateObj_preserves_immutable_protos h target _ o htgt hnotImm

theorem setElem_preserves_immutable_protos {h h' : Heap} {target idx v}
    (hs : h.setElem target idx v = some h') :
    ImmutableProtosPreserved h h' := by
  unfold Heap.setElem at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : (o.immutablePrototype || o.frozen) = true
    · simp [hflag] at hs
    · have hnotImm : o.immutablePrototype = false := by
        cases h1 : o.immutablePrototype <;> simp_all
      simp [hflag] at hs
      subst hs
      exact updateObj_preserves_immutable_protos h target _ o htgt hnotImm

theorem arrayPush_preserves_immutable_protos {h h' : Heap} {target v}
    (hs : h.arrayPush target v = some h') :
    ImmutableProtosPreserved h h' := by
  unfold Heap.arrayPush at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : ((o.immutablePrototype || o.frozen) || !o.extensible) = true
    · simp [hflag] at hs
    · have hnotImm : o.immutablePrototype = false := by
        cases h1 : o.immutablePrototype <;> simp_all
      simp [hflag] at hs
      subst hs
      exact updateObj_preserves_immutable_protos h target _ o htgt hnotImm

/-! ### Part B: Capability Unforgeability under Pure JS Execution -/

/-- Authority-boundedness for an object: all own property values and array elements
    contain only `HostCap` IDs in `S`. -/
def Obj.capAllowed (S : CapId → Prop) (o : Obj) : Prop :=
  (∀ k d, o.props k = some d → d.value.capAllowed S) ∧
  (∀ v ∈ o.elems, v.capAllowed S)

/-- Authority-boundedness for a heap: every live object satisfies `Obj.capAllowed S`. -/
def Heap.capAllowed (S : CapId → Prop) (h : Heap) : Prop :=
  ∀ id o, h.objs id = some o → o.capAllowed S

/-- A heap contains no `HostCap` anywhere (in particular, `globalThis` has no `HostCap`). -/
def Heap.noHostCap (h : Heap) : Prop :=
  h.capAllowed (fun _ => False)

theorem Obj.setOwnProp_capAllowed {S : CapId → Prop} {o : Obj} {k : PropKey} {d : Option PropDesc}
    (ho : o.capAllowed S) (hd : ∀ desc, d = some desc → desc.value.capAllowed S) :
    (o.setOwnProp k d).capAllowed S := by
  refine ⟨fun k' desc hk' => ?_, ho.2⟩
  simp only [Obj.setOwnProp] at hk'
  by_cases heq : k' = k
  · simp [heq] at hk'
    exact hd desc hk'
  · simp [heq] at hk'
    exact ho.1 k' desc hk'

theorem Heap.updateObj_capAllowed {S : CapId → Prop} {h : Heap} {id : ObjId} {o : Obj}
    (hh : h.capAllowed S) (ho : o.capAllowed S) :
    (h.updateObj id o).capAllowed S := by
  intro id' o' hid'
  unfold Heap.updateObj at hid'
  split at hid'
  · by_cases heq : id' = id
    · simp [heq] at hid'
      subst hid'
      exact ho
    · simp [heq] at hid'
      exact hh id' o' hid'
  · exact hh id' o' hid'

theorem Heap.allocObj_capAllowed {S : CapId → Prop} {h : Heap} {o : Obj}
    (hh : h.capAllowed S) (ho : o.capAllowed S) :
    (h.allocObj o).2.capAllowed S := by
  intro id' o' hid'
  simp only [Heap.allocObj] at hid'
  by_cases heq : id' = h.nextId
  · simp [heq] at hid'
    subst hid'
    exact ho
  · simp [heq] at hid'
    exact hh id' o' hid'

theorem Heap.getProp_capAllowed {S : CapId → Prop} {h : Heap}
    (hh : h.capAllowed S) :
    ∀ fuel id k v, h.getProp fuel id k = some v → v.capAllowed S := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hv; cases hv
  | succ fuel ih =>
    intro id k v hv
    unfold Heap.getProp at hv
    cases hid : h.objs id with
    | none => simp [hid] at hv
    | some o =>
      simp only [hid] at hv
      cases hpk : o.props k with
      | some d =>
        simp only [hpk, Option.some.injEq] at hv
        subst hv
        exact (hh id o hid).1 k d hpk
      | none =>
        simp only [hpk] at hv
        cases hproto : o.proto with
        | none =>
          simp only [hproto, Option.some.injEq] at hv
          subst hv
          trivial
        | some pid =>
          simp only [hproto] at hv
          exact ih pid k v hv

theorem Heap.ordinarySet_capAllowed {S : CapId → Prop} {h h' : Heap} {fuel receiver k v}
    (hh : h.capAllowed S) (hv : v.capAllowed S)
    (hs : h.ordinarySet fuel receiver k v = some h') :
    h'.capAllowed S := by
  unfold Heap.ordinarySet at hs
  cases hrec : h.objs receiver with
  | none => simp [hrec] at hs
  | some r =>
    simp only [hrec] at hs
    by_cases hflag : (r.immutablePrototype || r.frozen) = true
    · simp [hflag] at hs
    · simp only [hflag] at hs
      cases hpk : r.props k with
      | some d =>
        simp only [hpk] at hs
        by_cases hw : d.writable = true
        · simp [hw] at hs
          subst hs
          refine Heap.updateObj_capAllowed hh (Obj.setOwnProp_capAllowed (hh receiver r hrec) ?_)
          intro desc hdesc
          injection hdesc with hdeq
          subst hdeq
          exact hv
        · simp [hw] at hs
      | none =>
        simp only [hpk] at hs
        by_cases hblk : (h.blockedByUserProto fuel r.proto k || !r.extensible) = true
        · simp [hblk] at hs
        · simp [hblk] at hs
          subst hs
          refine Heap.updateObj_capAllowed hh (Obj.setOwnProp_capAllowed (hh receiver r hrec) ?_)
          intro desc hdesc
          injection hdesc with hdeq
          subst hdeq
          exact hv

theorem Heap.defineOwnProp_capAllowed {S : CapId → Prop} {h h' : Heap} {target k d}
    (hh : h.capAllowed S) (hd : d.value.capAllowed S)
    (hs : h.defineOwnProp target k d = some h') :
    h'.capAllowed S := by
  unfold Heap.defineOwnProp at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : (o.immutablePrototype || o.frozen) = true
    · simp [hflag] at hs
    · simp only [hflag] at hs
      cases hpk : o.props k with
      | some prev =>
        simp only [hpk] at hs
        by_cases hc : (!prev.configurable) = true
        · simp [hc] at hs
        · simp [hc] at hs
          subst hs
          refine Heap.updateObj_capAllowed hh (Obj.setOwnProp_capAllowed (hh target o htgt) ?_)
          intro desc hdesc
          injection hdesc with hdeq
          subst hdeq
          exact hd
      | none =>
        simp only [hpk] at hs
        by_cases he : (!o.extensible) = true
        · simp [he] at hs
        · simp [he] at hs
          subst hs
          refine Heap.updateObj_capAllowed hh (Obj.setOwnProp_capAllowed (hh target o htgt) ?_)
          intro desc hdesc
          injection hdesc with hdeq
          subst hdeq
          exact hd

theorem Heap.deleteProp_capAllowed {S : CapId → Prop} {h h' : Heap} {target k}
    (hh : h.capAllowed S)
    (hs : h.deleteProp target k = some h') :
    h'.capAllowed S := by
  unfold Heap.deleteProp at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : (o.immutablePrototype || o.frozen) = true
    · simp [hflag] at hs
    · simp only [hflag] at hs
      cases hpk : o.props k with
      | some prev =>
        simp only [hpk] at hs
        by_cases hc : (!prev.configurable) = true
        · simp [hc] at hs
        · simp [hc] at hs
          subst hs
          refine Heap.updateObj_capAllowed hh (Obj.setOwnProp_capAllowed (hh target o htgt) ?_)
          intro _ hnone
          cases hnone
      | none =>
        simp [hpk] at hs
        subst hs
        exact hh

theorem Heap.setPrototypeOf_capAllowed {S : CapId → Prop} {h h' : Heap} {target newProto}
    (hh : h.capAllowed S)
    (hs : h.setPrototypeOf target newProto = some h') :
    h'.capAllowed S := by
  unfold Heap.setPrototypeOf at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : ((o.immutablePrototype || o.frozen) || !o.extensible) = true
    · simp [hflag] at hs
    · simp [hflag] at hs
      subst hs
      have ho := hh target o htgt
      exact Heap.updateObj_capAllowed hh ⟨ho.1, ho.2⟩

private theorem list_set_mem {α : Type} :
    ∀ (xs : List α) (idx : Nat) (v x : α), x ∈ xs.set idx v → x = v ∨ x ∈ xs
  | [], _, _, _, hx => by cases hx
  | _ :: xs, 0, v, x, hx => by
    simp only [List.set, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ hx)
  | y :: xs, idx + 1, v, x, hx => by
    simp only [List.set, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr List.mem_cons_self
    · rcases list_set_mem xs idx v x hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hx')

theorem Heap.setElem_capAllowed {S : CapId → Prop} {h h' : Heap} {target idx v}
    (hh : h.capAllowed S) (hv : v.capAllowed S)
    (hs : h.setElem target idx v = some h') :
    h'.capAllowed S := by
  unfold Heap.setElem at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : (o.immutablePrototype || o.frozen) = true
    · simp [hflag] at hs
    · simp [hflag] at hs
      subst hs
      have ho := hh target o htgt
      refine Heap.updateObj_capAllowed hh ⟨ho.1, fun x hx => ?_⟩
      rcases list_set_mem o.elems idx v x hx with rfl | hx'
      · exact hv
      · exact ho.2 x hx'

theorem Heap.arrayPush_capAllowed {S : CapId → Prop} {h h' : Heap} {target v}
    (hh : h.capAllowed S) (hv : v.capAllowed S)
    (hs : h.arrayPush target v = some h') :
    h'.capAllowed S := by
  unfold Heap.arrayPush at hs
  cases htgt : h.objs target with
  | none => simp [htgt] at hs
  | some o =>
    simp only [htgt] at hs
    by_cases hflag : ((o.immutablePrototype || o.frozen) || !o.extensible) = true
    · simp [hflag] at hs
    · simp [hflag] at hs
      subst hs
      have ho := hh target o htgt
      refine Heap.updateObj_capAllowed hh ⟨ho.1, fun x hx => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact ho.2 x hx'
      · exact hv

/-! ### Pure JS Operators (Arithmetic, Unary, Comparisons) -/

inductive ArithBinOp where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | shl | shr
  deriving DecidableEq, Repr

inductive UnaryOp where
  | neg | bitNot | logNot | typeOf
  deriving DecidableEq, Repr

inductive CmpOp where
  | eq | neq | strictEq | strictNeq | lt | le | gt | ge
  deriving DecidableEq, Repr

def Val.toInt : Val → Int
  | .undef => 0
  | .null => 0
  | .bool true => 1
  | .bool false => 0
  | .num n => n
  | .str _ => 0
  | .sym _ => 0
  | .obj _ => 0
  | .hostCap _ => 0

def Val.toBool : Val → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num n => n != 0
  | .str s => !s.isEmpty
  | .sym _ => true
  | .obj _ => true
  | .hostCap _ => true

def Val.typeOfStr : Val → String
  | .undef => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .sym _ => "symbol"
  | .obj _ => "object"
  | .hostCap _ => "object"

def evalArithBinOp (op : ArithBinOp) (a b : Val) : Val :=
  match op with
  | .add =>
    match a, b with
    | .str s1, .str s2 => .str (s1 ++ s2)
    | _, _ => .num (a.toInt + b.toInt)
  | .sub => .num (a.toInt - b.toInt)
  | .mul => .num (a.toInt * b.toInt)
  | .div => .num (if b.toInt == 0 then 0 else a.toInt / b.toInt)
  | .mod => .num (if b.toInt == 0 then 0 else a.toInt % b.toInt)
  | .bitAnd => .num (Int.ofNat (a.toInt.toNat &&& b.toInt.toNat))
  | .bitOr => .num (Int.ofNat (a.toInt.toNat ||| b.toInt.toNat))
  | .bitXor => .num (Int.ofNat (a.toInt.toNat ^^^ b.toInt.toNat))
  | .shl => .num (Int.ofNat (a.toInt.toNat <<< (b.toInt.toNat % 32)))
  | .shr => .num (Int.ofNat (a.toInt.toNat >>> (b.toInt.toNat % 32)))

def evalUnaryOp (op : UnaryOp) (a : Val) : Val :=
  match op with
  | .neg => .num (-a.toInt)
  | .bitNot => .num (-(a.toInt + 1))
  | .logNot => .bool (!a.toBool)
  | .typeOf => .str a.typeOfStr

def evalCmpOp (op : CmpOp) (a b : Val) : Val :=
  match op with
  | .eq => .bool (a == b)
  | .neq => .bool (a != b)
  | .strictEq => .bool (a == b)
  | .strictNeq => .bool (a != b)
  | .lt => .bool (a.toInt < b.toInt)
  | .le => .bool (a.toInt ≤ b.toInt)
  | .gt => .bool (a.toInt > b.toInt)
  | .ge => .bool (a.toInt ≥ b.toInt)

theorem evalArithBinOp_no_hostCap (op : ArithBinOp) (a b : Val) :
    (evalArithBinOp op a b).isHostCap = false := by
  cases op <;> simp [evalArithBinOp, Val.isHostCap]
  cases a <;> cases b <;> simp

theorem evalUnaryOp_no_hostCap (op : UnaryOp) (a : Val) :
    (evalUnaryOp op a).isHostCap = false := by
  cases op <;> simp [evalUnaryOp, Val.isHostCap]

theorem evalCmpOp_no_hostCap (op : CmpOp) (a b : Val) :
    (evalCmpOp op a b).isHostCap = false := by
  cases op <;> simp [evalCmpOp, Val.isHostCap]

/-! ### VM State & Small-Step Pure JS Semantics (including Indirect `eval`) -/

structure VMState where
  heap : Heap
  globalThis : ObjId
  regs : Nat → Val
  lexical : String → Val

def setReg (regs : Nat → Val) (r : Nat) (v : Val) : Nat → Val :=
  fun r' => if r' = r then v else regs r'

def setLex (lex : String → Val) (name : String) (v : Val) : String → Val :=
  fun x => if x = name then v else lex x

/-- Fresh evaluation frame for indirect `eval`: sees ONLY `globalThis` (in `r0`)
    and has an empty lexical environment (`fun _ => .undef`), never the caller's
    lexical or register capabilities. -/
def mkIndirectEvalState (h : Heap) (globalThis : ObjId) : VMState :=
  { heap := h
    globalThis := globalThis
    regs := fun r => if r = 0 then .obj globalThis else .undef
    lexical := fun _ => .undef }

/-- Authority-boundedness for a full VM state: every `HostCap` in the heap,
    register file, or lexical scope belongs to `S`. -/
def VMState.capAllowed (S : CapId → Prop) (st : VMState) : Prop :=
  st.heap.capAllowed S ∧
  (∀ r, (st.regs r).capAllowed S) ∧
  (∀ x, (st.lexical x).capAllowed S)

/-- Capability IDs already present in `st`'s module lexical or register scope. -/
def InModuleScope (st : VMState) (id : CapId) : Prop :=
  (∃ r, st.regs r = .hostCap id) ∨ (∃ x, st.lexical x = .hostCap id)

-- Mutually inductive small-step and multi-step execution relations over pure JS operations:
-- constants, moves, lexical loads/stores, arithmetic, unary ops, comparisons,
-- property/element operations, object/array allocation, and nested indirect `eval`
-- over `globalThis`.
mutual
  inductive Step : VMState → VMState → Prop where
    | loadConst {st : VMState} (dst : Nat) (v : Val) (hnc : v.isHostCap = false) :
        Step st { st with regs := setReg st.regs dst v }
    | mov {st : VMState} (dst src : Nat) :
        Step st { st with regs := setReg st.regs dst (st.regs src) }
    | loadLexical {st : VMState} (dst : Nat) (name : String) :
        Step st { st with regs := setReg st.regs dst (st.lexical name) }
    | storeLexical {st : VMState} (name : String) (src : Nat) :
        Step st { st with lexical := setLex st.lexical name (st.regs src) }
    | loadGlobal {st : VMState} (dst : Nat) :
        Step st { st with regs := setReg st.regs dst (.obj st.globalThis) }
    | arithBin {st : VMState} (op : ArithBinOp) (dst r1 r2 : Nat) :
        Step st { st with regs := setReg st.regs dst (evalArithBinOp op (st.regs r1) (st.regs r2)) }
    | unary {st : VMState} (op : UnaryOp) (dst r1 : Nat) :
        Step st { st with regs := setReg st.regs dst (evalUnaryOp op (st.regs r1)) }
    | cmp {st : VMState} (op : CmpOp) (dst r1 r2 : Nat) :
        Step st { st with regs := setReg st.regs dst (evalCmpOp op (st.regs r1) (st.regs r2)) }
    | getProp {st : VMState} (dst objReg : Nat) (oid : ObjId) (k : PropKey) (fuel : Nat) (v : Val)
        (hobj : st.regs objReg = .obj oid)
        (hget : st.heap.getProp fuel oid k = some v) :
        Step st { st with regs := setReg st.regs dst v }
    | setProp {st : VMState} (objReg valReg : Nat) (oid : ObjId) (k : PropKey) (fuel : Nat) (h' : Heap)
        (hobj : st.regs objReg = .obj oid)
        (hset : st.heap.ordinarySet fuel oid k (st.regs valReg) = some h') :
        Step st { st with heap := h' }
    | defineProp {st : VMState} (objReg valReg : Nat) (oid : ObjId) (k : PropKey)
        (writable configurable : Bool) (h' : Heap)
        (hobj : st.regs objReg = .obj oid)
        (hdef : st.heap.defineOwnProp oid k
          { value := st.regs valReg, writable := writable, configurable := configurable } = some h') :
        Step st { st with heap := h' }
    | deleteProp {st : VMState} (objReg : Nat) (oid : ObjId) (k : PropKey) (h' : Heap)
        (hobj : st.regs objReg = .obj oid)
        (hdel : st.heap.deleteProp oid k = some h') :
        Step st { st with heap := h' }
    | setProto {st : VMState} (objReg : Nat) (oid : ObjId) (newProto : Option ObjId) (h' : Heap)
        (hobj : st.regs objReg = .obj oid)
        (hsp : st.heap.setPrototypeOf oid newProto = some h') :
        Step st { st with heap := h' }
    | getElem {st : VMState} (dst arrReg : Nat) (oid : ObjId) (o : Obj) (idx : Nat)
        (hobj : st.regs arrReg = .obj oid)
        (hlookup : st.heap.objs oid = some o) :
        Step st { st with regs := setReg st.regs dst (o.elems.getD idx .undef) }
    | setElem {st : VMState} (arrReg valReg : Nat) (oid : ObjId) (idx : Nat) (h' : Heap)
        (hobj : st.regs arrReg = .obj oid)
        (hset : st.heap.setElem oid idx (st.regs valReg) = some h') :
        Step st { st with heap := h' }
    | arrayPush {st : VMState} (arrReg valReg : Nat) (oid : ObjId) (h' : Heap)
        (hobj : st.regs arrReg = .obj oid)
        (hpush : st.heap.arrayPush oid (st.regs valReg) = some h') :
        Step st { st with heap := h' }
    | getLength {st : VMState} (dst arrReg : Nat) (oid : ObjId) (o : Obj)
        (hobj : st.regs arrReg = .obj oid)
        (hlookup : st.heap.objs oid = some o) :
        Step st { st with regs := setReg st.regs dst (.num o.elems.length) }
    | newObject {st : VMState} (dst : Nat) (proto : Option ObjId) :
        Step st { st with
          heap := (st.heap.newObject proto).2
          regs := setReg st.regs dst (.obj (st.heap.newObject proto).1) }
    | newArray {st : VMState} (dst : Nat) (proto : Option ObjId) (elemRegs : List Nat) :
        Step st { st with
          heap := (st.heap.newArray proto (elemRegs.map st.regs)).2
          regs := setReg st.regs dst (.obj (st.heap.newArray proto (elemRegs.map st.regs)).1) }
    | indirectEval {st evalFinal : VMState} (dst resReg : Nat)
        (heval : StepStar (mkIndirectEvalState st.heap st.globalThis) evalFinal) :
        Step st { st with
          heap := evalFinal.heap
          regs := setReg st.regs dst (evalFinal.regs resReg) }

  inductive StepStar : VMState → VMState → Prop where
    | refl (st : VMState) : StepStar st st
    | trans {s1 s2 s3 : VMState} : Step s1 s2 → StepStar s2 s3 → StepStar s1 s3
end

private theorem setReg_capAllowed {S : CapId → Prop} {regs : Nat → Val} {dst : Nat} {v : Val}
    (hregs : ∀ r, (regs r).capAllowed S) (hv : v.capAllowed S) :
    ∀ r, (setReg regs dst v r).capAllowed S := by
  intro r
  unfold setReg
  split
  · exact hv
  · exact hregs r

private theorem setLex_capAllowed {S : CapId → Prop} {lex : String → Val} {name : String} {v : Val}
    (hlex : ∀ x, (lex x).capAllowed S) (hv : v.capAllowed S) :
    ∀ x, (setLex lex name v x).capAllowed S := by
  intro x
  unfold setLex
  split
  · exact hv
  · exact hlex x

private theorem mkIndirectEvalState_capAllowed {S : CapId → Prop} {h : Heap} {g : ObjId}
    (hh : h.capAllowed S) :
    (mkIndirectEvalState h g).capAllowed S := by
  refine ⟨hh, fun r => ?_, fun _ => trivial⟩
  simp only [mkIndirectEvalState]
  split <;> trivial

private theorem list_getD_capAllowed {S : CapId → Prop} (xs : List Val) (idx : Nat)
    (hxs : ∀ v ∈ xs, v.capAllowed S) :
    (xs.getD idx .undef).capAllowed S := by
  simp only [List.getD]
  cases h : xs[idx]? with
  | none => trivial
  | some v =>
    exact hxs v (List.mem_of_getElem? h)

/-! ### Main Theorems for Part B (Capability Unforgeability & Non-Escalation) -/

/-- Core invariant preservation: every multi-step pure JS execution trace (including
    nested indirect `eval`) preserves authority-boundedness `capAllowed S`. -/
theorem stepStar_preserves_capAllowed {S : CapId → Prop} {s1 s2 : VMState}
    (hsteps : StepStar s1 s2) :
    s1.capAllowed S → s2.capAllowed S := by
  refine @StepStar.rec
    (motive_1 := fun s1 s2 _ => s1.capAllowed S → s2.capAllowed S)
    (motive_2 := fun s1 s2 _ => s1.capAllowed S → s2.capAllowed S)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    s1 s2 hsteps
  · -- loadConst
    rintro st dst v hnc ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs (Val.capAllowed_of_not_hostCap hnc), hlex⟩
  · -- mov
    rintro st dst src ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs (hregs src), hlex⟩
  · -- loadLexical
    rintro st dst name ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs (hlex name), hlex⟩
  · -- storeLexical
    rintro st name src ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, hregs, setLex_capAllowed hlex (hregs src)⟩
  · -- loadGlobal
    rintro st dst ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs trivial, hlex⟩
  · -- arithBin
    rintro st op dst r1 r2 ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs
      (Val.capAllowed_of_not_hostCap (evalArithBinOp_no_hostCap op _ _)), hlex⟩
  · -- unary
    rintro st op dst r1 ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs
      (Val.capAllowed_of_not_hostCap (evalUnaryOp_no_hostCap op _)), hlex⟩
  · -- cmp
    rintro st op dst r1 r2 ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs
      (Val.capAllowed_of_not_hostCap (evalCmpOp_no_hostCap op _ _)), hlex⟩
  · -- getProp
    rintro st dst objReg oid k fuel v _ hget ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs (Heap.getProp_capAllowed hheap fuel oid k v hget), hlex⟩
  · -- setProp
    rintro st objReg valReg oid k fuel h' _ hset ⟨hheap, hregs, hlex⟩
    exact ⟨Heap.ordinarySet_capAllowed hheap (hregs valReg) hset, hregs, hlex⟩
  · -- defineProp
    rintro st objReg valReg oid k w c h' _ hdef ⟨hheap, hregs, hlex⟩
    exact ⟨Heap.defineOwnProp_capAllowed hheap (hregs valReg) hdef, hregs, hlex⟩
  · -- deleteProp
    rintro st objReg oid k h' _ hdel ⟨hheap, hregs, hlex⟩
    exact ⟨Heap.deleteProp_capAllowed hheap hdel, hregs, hlex⟩
  · -- setProto
    rintro st objReg oid newProto h' _ hsp ⟨hheap, hregs, hlex⟩
    exact ⟨Heap.setPrototypeOf_capAllowed hheap hsp, hregs, hlex⟩
  · -- getElem
    rintro st dst arrReg oid o idx _ hlookup ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs
      (list_getD_capAllowed o.elems idx (hheap oid o hlookup).2), hlex⟩
  · -- setElem
    rintro st arrReg valReg oid idx h' _ hset ⟨hheap, hregs, hlex⟩
    exact ⟨Heap.setElem_capAllowed hheap (hregs valReg) hset, hregs, hlex⟩
  · -- arrayPush
    rintro st arrReg valReg oid h' _ hpush ⟨hheap, hregs, hlex⟩
    exact ⟨Heap.arrayPush_capAllowed hheap (hregs valReg) hpush, hregs, hlex⟩
  · -- getLength
    rintro st dst arrReg oid o _ _ ⟨hheap, hregs, hlex⟩
    exact ⟨hheap, setReg_capAllowed hregs trivial, hlex⟩
  · -- newObject
    rintro st dst proto ⟨hheap, hregs, hlex⟩
    exact ⟨Heap.allocObj_capAllowed hheap ⟨(fun _ _ h => by simp at h), (fun _ h => by cases h)⟩,
      setReg_capAllowed hregs trivial, hlex⟩
  · -- newArray
    rintro st dst proto elemRegs ⟨hheap, hregs, hlex⟩
    refine ⟨Heap.allocObj_capAllowed hheap ⟨(fun _ _ h => by simp at h), ?_⟩,
      setReg_capAllowed hregs trivial, hlex⟩
    intro v hv
    simp only [List.mem_map] at hv
    rcases hv with ⟨r, _, rfl⟩
    exact hregs r
  · -- indirectEval
    rintro st evalFinal dst resReg _ iheval ⟨hheap, hregs, hlex⟩
    have hevalOk := iheval (mkIndirectEvalState_capAllowed hheap)
    exact ⟨hevalOk.1, setReg_capAllowed hregs (hevalOk.2.1 resReg), hlex⟩
  · -- refl
    intro _ h1
    exact h1
  · -- trans
    intro _ _ _ _ _ ihStep ihRest h1
    exact ihRest (ihStep h1)

/-- Single-step authority preservation. -/
theorem step_preserves_capAllowed {S : CapId → Prop} {s1 s2 : VMState}
    (hstep : Step s1 s2) (h1 : s1.capAllowed S) :
    s2.capAllowed S :=
  stepStar_preserves_capAllowed (StepStar.trans hstep (StepStar.refl _)) h1

/-- Global immutability across arbitrary JS execution (including indirect `eval`):
    no sequence of pure JS steps can ever modify any `immutable_prototype` object. -/
theorem stepStar_preserves_immutable_protos {s1 s2 : VMState}
    (hsteps : StepStar s1 s2) :
    ImmutableProtosPreserved s1.heap s2.heap := by
  refine @StepStar.rec
    (motive_1 := fun s1 s2 _ => ImmutableProtosPreserved s1.heap s2.heap)
    (motive_2 := fun s1 s2 _ => ImmutableProtosPreserved s1.heap s2.heap)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    s1 s2 hsteps
  · intro _ _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _ _ _ _ _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _ _ _ _ _ _ hset; exact ordinarySet_preserves_immutable_protos hset
  · intro _ _ _ _ _ _ _ _ _ hdef; exact defineOwnProp_preserves_immutable_protos hdef
  · intro _ _ _ _ _ _ hdel; exact deleteProp_preserves_immutable_protos hdel
  · intro _ _ _ _ _ _ hsp; exact setPrototypeOf_preserves_immutable_protos hsp
  · intro _ _ _ _ _ _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _ _ _ _ _ hset; exact setElem_preserves_immutable_protos hset
  · intro _ _ _ _ _ _ hpush; exact arrayPush_preserves_immutable_protos hpush
  · intro _ _ _ _ _ _ _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _; exact allocObj_preserves_immutable_protos _ _
  · intro _ _ _ _; exact allocObj_preserves_immutable_protos _ _
  · intro _ _ _ _ _ iheval; exact iheval
  · intro _; exact ImmutableProtosPreserved.refl _
  · intro _ _ _ _ _ ih1 ih2; exact ImmutableProtosPreserved.trans ih1 ih2

/-- Single-step `immutable_prototype` preservation. -/
theorem step_preserves_immutable_protos {s1 s2 : VMState} (hstep : Step s1 s2) :
    ImmutableProtosPreserved s1.heap s2.heap :=
  stepStar_preserves_immutable_protos (StepStar.trans hstep (StepStar.refl _))

/-- Headline Capability Unforgeability Theorem (LLP 0002 Target 4):
    Starting from any state `st₀` whose heap (including `globalThis`) contains no `HostCap`,
    any `HostCap id` reachable after arbitrarily many pure JS operations (arithmetic,
    comparisons, property ops, object/array creation, and indirect `eval` over `globalThis`)
    MUST already have been present in `st₀`'s module lexical or register scope. -/
theorem host_cap_unforgeable {st₀ st : VMState}
    (hHeapNoCap : st₀.heap.noHostCap)
    (hsteps : StepStar st₀ st) :
    (∀ r id, st.regs r = .hostCap id → InModuleScope st₀ id) ∧
    (∀ x id, st.lexical x = .hostCap id → InModuleScope st₀ id) ∧
    (∀ oid o k d id, st.heap.objs oid = some o → o.props k = some d →
      d.value = .hostCap id → InModuleScope st₀ id) ∧
    (∀ oid o id, st.heap.objs oid = some o → .hostCap id ∈ o.elems →
      InModuleScope st₀ id) := by
  have hinit : st₀.capAllowed (InModuleScope st₀) := by
    refine ⟨?_, ?_, ?_⟩
    · intro oid o ho
      have ⟨hp, he⟩ := hHeapNoCap oid o ho
      refine ⟨fun k d hkd => ?_, fun v hv => ?_⟩
      · have := hp k d hkd
        cases hv' : d.value <;> simp [Val.capAllowed, hv'] at this ⊢
      · have := he v hv
        cases v <;> simp [Val.capAllowed] at this ⊢
    · intro r
      cases hr : st₀.regs r with
      | hostCap id => exact Or.inl ⟨r, hr⟩
      | _ => trivial
    · intro x
      cases hx : st₀.lexical x with
      | hostCap id => exact Or.inr ⟨x, hx⟩
      | _ => trivial
  have hfinal := stepStar_preserves_capAllowed hsteps hinit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r id hr
    have h := hfinal.2.1 r
    rw [hr] at h
    exact h
  · intro x id hx
    have h := hfinal.2.2 x
    rw [hx] at h
    exact h
  · intro oid o k d id ho hkd hv
    have h := (hfinal.1 oid o ho).1 k d hkd
    rw [hv] at h
    exact h
  · intro oid o id ho hmem
    exact (hfinal.1 oid o ho).2 (.hostCap id) hmem

/-- Corollary (Zero-Capability Isolation):
    If a module starts with no `HostCap` in its heap (`globalThis`), registers, or lexical scope,
    no pure JS execution can ever produce a `HostCap` value anywhere. -/
theorem zero_cap_isolation {st₀ st : VMState}
    (hHeapNoCap : st₀.heap.noHostCap)
    (hRegsNoCap : ∀ r, (st₀.regs r).isHostCap = false)
    (hLexNoCap : ∀ x, (st₀.lexical x).isHostCap = false)
    (hsteps : StepStar st₀ st) :
    st.heap.noHostCap ∧
    (∀ r, (st.regs r).isHostCap = false) ∧
    (∀ x, (st.lexical x).isHostCap = false) := by
  have hinit : st₀.capAllowed (fun _ => False) :=
    ⟨hHeapNoCap,
     fun r => (Val.not_hostCap_iff_capAllowed_empty _).mp (hRegsNoCap r),
     fun x => (Val.not_hostCap_iff_capAllowed_empty _).mp (hLexNoCap x)⟩
  have hfinal := stepStar_preserves_capAllowed hsteps hinit
  exact ⟨hfinal.1,
    fun r => (Val.not_hostCap_iff_capAllowed_empty _).mpr (hfinal.2.1 r),
    fun x => (Val.not_hostCap_iff_capAllowed_empty _).mpr (hfinal.2.2 x)⟩

/-- Corollary (Indirect `eval` Non-Escalation):
    Even when the caller module holds `HostCap`s in its lexical/register scope, as long as
    `globalThis` / the heap contains no `HostCap`, an indirect `eval` frame over `globalThis`
    cannot obtain ANY `HostCap` — neither forged nor leaked from the caller's lexical scope. -/
theorem indirect_eval_cannot_escalate {caller evalFinal : VMState}
    (hHeapNoCap : caller.heap.noHostCap)
    (heval : StepStar (mkIndirectEvalState caller.heap caller.globalThis) evalFinal) :
    evalFinal.heap.noHostCap ∧
    (∀ r, (evalFinal.regs r).isHostCap = false) ∧
    (∀ x, (evalFinal.lexical x).isHostCap = false) := by
  have hfinal := stepStar_preserves_capAllowed heval (mkIndirectEvalState_capAllowed hHeapNoCap)
  exact ⟨hfinal.1,
    fun r => (Val.not_hostCap_iff_capAllowed_empty _).mpr (hfinal.2.1 r),
    fun x => (Val.not_hostCap_iff_capAllowed_empty _).mpr (hfinal.2.2 x)⟩

end IbexFormal.CapSec
