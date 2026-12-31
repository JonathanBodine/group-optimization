import GeneralDeltaChallenges.ForestTerminal
import GeneralDeltaIP.ForestLimits.Results

/-! # Terminal bounds for the table restricted to the retained labels -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset ForestLift StarCode
open scoped Classical

theorem terminals_ok : Terminals := by
  intro N m d D P T w valid root close
  obtain ⟨small,clean⟩ := canonical T (w.chart T) close
  have eq : D.cuts T P = marks T (w.chart T) := by
    ext t
    simp only [Table.cuts,marks,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,he,h⟩
      exact ⟨⟨e,he⟩,h⟩
    rintro ⟨e,h⟩
    exact ⟨e.val,e.property,h⟩
  have existsRoot : (roots T).Nonempty := by
    obtain ⟨o,ho⟩ := root
    have off : o ∉ T.P o := by simp [ho]
    exact ⟨o,mem_filter.mpr ⟨mem_univ _,off⟩⟩
  let v := (roots T).min' existsRoot
  have hv : v ∈ roots T := min'_mem _ _
  have emp : T.P v = ∅ := valid.1 v (mem_filter.mp hv).2
  simp only [Table.terminals,eq,step,dite_eq_left existsRoot]
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add small ?_),⟨v,?_,emp⟩,?_⟩
  · simp
  · exact mem_union.mpr (Or.inr (mem_insert_self _ _))
  intro e he
  exact clean_mono (clean ⟨e,he⟩) subset_union_left

end GroupOptimization.GeneralDeltaIP.ForestCode
