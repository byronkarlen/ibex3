/-
  Automated Lean 4 axiom audit for ibex3 (LLP 0002 / LLP 0015 / LLP 0015.001).
  Run via `cd formal && lake env lean CheckAxioms.lean`.
  Output must contain ZERO `sorryAx`, ZERO native/compiler-trust axioms
  (`bv_decide`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`),
  and ZERO custom axioms — strictly Lean's three standard kernel axioms
  (`propext`, `Classical.choice`, `Quot.sound`) only.

  @ref LLP 0015#6-phased-execution-plan — Lean 4 axiom audit
  @ref LLP 0015.001#2-settled-scope-1b--bounded-repair--tcb-shrink-100150-loc — pure 3-axiom boundary
-/

import IbexFormal

#print axioms IbexFormal.canonical_nan_is_number
#print axioms IbexFormal.number_cannot_forge_host_cap
#print axioms IbexFormal.host_cap_sound
#print axioms IbexFormal.ptr_tags_disjoint
#print axioms IbexFormal.small_value_host_cap_disjoint

#print axioms IbexFormal.Verifier.verifyStream_sound
#print axioms IbexFormal.Verifier.verifyStream_callBuiltin_allowlisted
#print axioms IbexFormal.Verifier.privileged_builtins_forbidden
#print axioms IbexFormal.Verifier.verifyExcHandler_sound

#print axioms IbexFormal.Gc.cheney_evac_preserves_reachability
#print axioms IbexFormal.Gc.unified_cap_monotone_no_overflow

#print axioms IbexFormal.CapSec.host_cap_unforgeable
#print axioms IbexFormal.CapSec.zero_cap_isolation
#print axioms IbexFormal.CapSec.immutable_proto_rejects_direct_mutations
#print axioms IbexFormal.CapSec.indirect_eval_cannot_escalate

#print axioms IbexFormal.ShapePic.pic4_get_equiv
#print axioms IbexFormal.ShapePic.pic4_put_equiv
#print axioms IbexFormal.ShapePic.protoMutation_bumps_epoch

#print axioms IbexFormal.CoreIsa.evalStep_safe
#print axioms IbexFormal.CoreIsa.evalFuel_valid_never_traps_oob

#print axioms IbexFormal.IbexTs.bounds_eliminated_lt_sound
#print axioms IbexFormal.IbexTs.bounds_eliminated_le_sound
#print axioms IbexFormal.IbexTs.no_alloc_fixed_point_sound
#print axioms IbexFormal.IbexTs.entry_exclusivity_disjoint_bytes
#print axioms IbexFormal.IbexTs.entry_exclusivity_elements_disjoint
#print axioms IbexFormal.IbexTs.slab_at_field_in_bounds
#print axioms IbexFormal.IbexTs.slab_str_slice_in_bounds
#print axioms IbexFormal.IbexTs.binary_rw_width_in_bounds
#print axioms IbexFormal.IbexTs.str_slice_subrange_sound
#print axioms IbexFormal.IbexTs.bounds_eliminated_stencil_sound
#print axioms IbexFormal.IbexTs.bounds_eliminated_downward_sound
#print axioms IbexFormal.IbexTs.zone_diff_bounds_sound
#print axioms IbexFormal.IbexTs.midpoint_binary_search_in_bounds
#print axioms IbexFormal.IbexTs.counted_for_i64_no_overflow
#print axioms IbexFormal.IbexTs.i53_checked_add_sound
#print axioms IbexFormal.IbexTs.subrange_disjoint_propagates

#print axioms IbexFormal.Farkas.checkFarkasCert_sound
#print axioms IbexFormal.Farkas.parser_3var_farkas_replay
#print axioms IbexFormal.Farkas.index_2d_in_bounds
#print axioms IbexFormal.Farkas.tnum_and_sound
#print axioms IbexFormal.Farkas.transfer_preserves_sum
#print axioms IbexFormal.Farkas.swap_preserves_pair_sum
