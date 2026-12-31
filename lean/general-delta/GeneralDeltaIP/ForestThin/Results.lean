import GeneralDeltaChallenges.ForestSector
import GeneralDeltaIP.StarSpan.Results
import GeneralDeltaIP.Binary.CutOrder
import GeneralDeltaIP.Saturation.RankLoss

/-! # The rank cost of a separation through a bounded set of vertices -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Binary Saturation StarRepair Subdivision
open scoped Classical

theorem thinCut : ThinCut := by
  intro V E _ _ D k a z L cap near S P sep
  let g (v : V) := if v ∈ S then 0 else diff (ZMod 2) a z (Pi.single v 1)
  let U := Submodule.span (ZMod 2) (Set.range g)
  have away (v : V) (e : E) (miss : v ∈ S ∨ e ∉ star a z v) : g v e = 0 := by
    by_cases hv : v ∈ S
    · simp [g,hv]
    rw [show g v = _ from ite_eq_right hv]
    change (Pi.single v 1 : V → ZMod 2) (z e) - (Pi.single v 1 : V → ZMod 2) (a e) = 0
    by_cases eq : a e = z e
    · rw [eq,sub_self]
    have off := miss.resolve_left hv
    have left : a e ≠ v := fun h ↦ off ⟨eq,Or.inl h⟩
    have right : z e ≠ v := fun h ↦ off ⟨eq,Or.inr h⟩
    simp [left,right]
  have zero : cutOrder U P = 0 := by
    apply (cutOrder_eq_zero_iff U P).mpr
    refine le_antisymm (sectionSpace_le_project _ _) ?_
    unfold U
    rw [project,Submodule.map_span,← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    by_cases sub : v ∉ S ∧ star a z v ⊆ Pᶜ
    · have eq : restrictCoords (ZMod 2) P (g v) = 0 :=
        funext fun e ↦ away v e (Or.inr (fun h ↦ sub.2 h e.property))
      rw [Function.comp_apply,eq]
      exact Submodule.zero_mem _
    refine mem_sectionSpace.mpr ⟨g v,Submodule.subset_span ⟨v,rfl⟩,?_,rfl⟩
    funext e
    apply away
    by_cases hv : v ∈ S
    · exact Or.inl hv
    have onLeft := (sep v hv).resolve_right (fun h ↦ sub ⟨hv,h⟩)
    exact Or.inr (fun h ↦ e.property (onLeft h))
  have close : distance U (tension (ZMod 2) a z) ≤ S.card := parity a z S
  rw [distance_comm] at close
  have dist := (distance_triangle (modTwo L) _ U).trans (Nat.add_le_add near close)
  have binary := cutOrder_le_add_two_mul_distance (modTwo L) U P
  have lo := rank_loss_le_log_of_atMost (Cap.rho_le_iff.mp cap) P
  have hi := rank_loss_le_log_of_atMost (Cap.rho_le_iff.mp cap) Pᶜ
  have q := cutOrder_add_finrank L P
  have b := cutOrder_add_finrank (modTwo L) P
  rw [finrank_modTwo] at b
  omega

end GroupOptimization.GeneralDeltaIP.ForestLift
