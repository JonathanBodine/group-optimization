import GeneralDeltaIP.GridKeep.Results
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.GridCapacity.Results

/-! # Selecting an exact capacity between the initial overlap and the minimum cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem exactLink : ExactLink := by
  intro E _ U S T k sep low high
  obtain ⟨J,link,big⟩ := maximumLink U S T k sep high
  let choices := {H : Set E | H ⊆ J ∧ k ≤ capacity U S T H}
  obtain ⟨H,⟨sub,enough⟩,best⟩ :=
    Set.exists_min_image choices Set.ncard choices.toFinite ⟨J,Set.Subset.rfl,big⟩
  have good := link.subset sub
  refine ⟨H,good,le_antisymm ?_ enough⟩
  rw [good.formula]
  rcases H.eq_empty_or_nonempty with empty|⟨e,he⟩
  · rw [empty]
    simpa [nullity] using low
  let L := H \ {e}
  have lt : L.ncard < H.ncard :=
    Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun h ↦ (h he).2 rfl⟩
  have sl : L ⊆ H := Set.sdiff_subset
  have small : capacity U S T L < k :=
    lt_of_not_ge fun h ↦ lt.not_ge (best L ⟨sl.trans sub,h⟩)
  rw [(good.subset sl).formula] at small
  have cover : H ⊆ insert e L := by
    intro i hi
    by_cases eq : i = e
    · exact .inl eq
    exact .inr ⟨hi,eq⟩
  have count := (Set.ncard_le_ncard cover).trans (Set.ncard_insert_le _ _)
  have rank := Linking.mono (center U (S ∪ T)) sl
  unfold nullity at *
  omega

theorem pinShrink : PinShrink := by
  intro E _ U S T k sep ind high
  have low : overlap U S T ≤ k := by
    have := Capacity.card U S
    have := Capacity.card U T
    rw [Set.ncard_union_eq sep] at ind
    unfold overlap
    omega
  obtain ⟨J,link,eq⟩ := exactLink U S T k sep low high
  exact ⟨J,link,eq,keepLink U S T J k sep ind link eq⟩

end GroupOptimization.GeneralDeltaIP.Grid
