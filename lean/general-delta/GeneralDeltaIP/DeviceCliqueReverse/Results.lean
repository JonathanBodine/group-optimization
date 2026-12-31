import GeneralDeltaChallenges.DeviceClique
import GeneralDeltaIP.DeviceTurns.Results

/-! # Undoing a family of disjoint star replacements -/

namespace GroupOptimization.GeneralDeltaIP.DeviceClique

open Device Finset
open scoped Classical

theorem reverse_of_undo (one : Undo) : Reverse := by
  intro E I C _ _ U q P R r J apart free surv thin active
  induction J using Finset.induction_on generalizing q P with
  | empty =>
    rw [turn_empty,Submodule.map_id] at surv
    exact ⟨q,P,surv⟩
  | @insert i J hi ih =>
    have mem := mem_insert_self i J
    have sub : J ⊆ insert i J := subset_insert _ _
    have next : shift (r i) ∈ U.map (turn r J) :=
      ⟨_,free i mem,apart.turn_shift hi⟩
    rw [apart.turn_insert hi,Submodule.map_comp] at surv
    obtain ⟨q',P',prev,moved⟩ := one _ q P R (r i) (apart.1 i mem) next surv (thin i mem) active
    refine ih q' P' (apart.mono sub) (fun j hj ↦ free j (sub hj)) prev ?_
    intro j hj
    have dis := apart.2 j (sub hj) i mem (fun eq ↦ hi (eq ▸ hj))
    have old : q' ⁻¹' Set.range (r j) ⊆ q ⁻¹' Set.range (r j) := by
      intro a ha
      change q a ∈ Set.range (r j)
      rcases moved a with eq | both
      · rw [← eq]
        exact ha
      exact (Set.disjoint_left.mp dis ha both.2).elim
    exact fun _ ha _ hb ↦ thin j (sub hj) (old ha) (old hb)

end GroupOptimization.GeneralDeltaIP.DeviceClique
