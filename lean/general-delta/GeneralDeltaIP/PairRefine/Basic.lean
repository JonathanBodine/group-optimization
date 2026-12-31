import GeneralDeltaChallenges.PairRefine
import GeneralDeltaIP.CellRoute.Results
import GeneralDeltaIP.CellOrder.Results
import GeneralDeltaIP.Flags.Bounds

/-! # Large opposite shores force every triangle cell to be small -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Finset Matrix Module Binary Function Clique Relations
open scoped Classical

theorem outside_large {E C : Type} [Fintype E] {S : Set E} {tag : E → C}
    {w : ℕ} (refines : Refines tag (shore S))
    (left : w < Nat.card S) (right : w < Nat.card ↥(Sᶜ : Set E)) (c : C) :
    w < Nat.card ↥((tag ⁻¹' {c})ᶜ : Set E) := by
  by_cases hit : ∃ i ∈ S, tag i = c
  · obtain ⟨i,hi,eq⟩ := hit
    refine right.trans_le (Nat.card_mono (Set.toFinite _) ?_)
    intro j hj same
    have bad : shore S i = shore S j := refines i j (eq.trans (Eq.symm same))
    simp [shore,hi,show j ∉ S from hj] at bad
  exact left.trans_le (Nat.card_mono (Set.toFinite _) (fun i hi same ↦ hit ⟨i,hi,same⟩))

theorem joinCells_of_refine (refineJoin : RefineJoin) : JoinCells := by
  intro E _ U J S g b mono controlled hd join left right
  obtain ⟨C,V,iC,iV,tag,A,f,refines,eq,cells⟩ := refineJoin J S join
  refine ⟨C,V,iC,iV,tag,A,f,eq,cells,fun c ↦ ?_⟩
  have low : cutOrder U (tag ⁻¹' {c}) ≤ 2 + 2*b := by
    refine (cutOrder_le_add_two_mul_distance U J _).trans
      (Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 hd))
    rw [eq]
    exact cells.cutOrder_le c
  exact (min_le_iff.mp ((controlled _).trans (mono low))).resolve_right
    (not_le.mpr (outside_large refines left right c))

theorem joinBound_of_cells (cells : JoinCells) : JoinBound := by
  intro k b g mono _
  obtain ⟨a,h⟩ := smallCellDistance (2 ^ (k+1) - 2) b (g (2+2*b))
  refine ⟨a,?_⟩
  intro E _ U J S ht hc hd hj left right
  exact h U J ((flagBound U).trans (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ht)) _)) hd
    (cells U J S g b mono hc hd hj left right)

end GroupOptimization.GeneralDeltaIP.Pair
