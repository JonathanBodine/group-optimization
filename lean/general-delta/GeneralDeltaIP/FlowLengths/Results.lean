import GeneralDeltaIP.FlowLengths.Exceptions

/-! # Uniform trace bounds for the ordered repair algorithm -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs Lengths
open scoped Classical

theorem traceBounds : TraceBounds := by
  intro G _ _
  let g := Fintype.card G
  refine ⟨6*g,?_⟩
  intro P C U N c u n
  refine ⟨limit g U C P, g^2 + g + cap g U C P N,?_⟩
  intro r B J E R A H t y Ls ok tr pos lb ub _ τ b
  have bp : 0 < b := by unfold b τ; positivity
  intro good rare
  let z := rate A R y Ls b
  let Q := heavy (J := J) N z
  let F := J.rare H τ ∪ J.still y ∪ Q
  refine ⟨walks Ls,F,?_,walk_cost ok tr pos u c lb ub good,included Ls,?_,?_⟩
  · rw [size]
    exact (Nat.mul_le_mul_left 2 tr.few.le).trans (Nat.le_add_right ..)
  · have bound : Q.card ≤ cap g U C P N :=
      heavy_card (J := J) (z := z) (rate_nn ok good bp) (total_rate ok tr pos u c lb ub good)
    exact (card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add rare tr.quiet.le)) bound)
  intro i off ne
  have small : i ∉ Q := fun hi ↦ off (mem_union_right _ hi)
  have no : i ∉ J.rare H τ ∪ J.still y := fun hi ↦ off (mem_union_left _ hi)
  have move : J.move i (y i) ≠ 0 :=
    fun eq ↦ no (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ne,eq⟩))
  obtain ⟨change,base,hot⟩ := light ok good bp n i small
  exact ⟨fun hi ↦ no (mem_union_left _ hi),move,coordinate tr i,change,base,toll_small good tr hot⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables
