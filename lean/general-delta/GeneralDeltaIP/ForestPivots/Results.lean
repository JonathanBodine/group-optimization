import GeneralDeltaChallenges.ForestNormalize
import GeneralDeltaIP.ForestReference.Results

/-! # The forest pivots span every column in tree coordinates -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

theorem pivotRank : PivotRank := by
  intro V E _ _ T a z P r x y piv
  rw [read_rows,← rank_columns,← rank_columns]
  let F := chart T a z r x y
  let B := fun e : Set.range P.atEdge ↦ F e.val
  suffices colSpan B = colSpan F by rw [this]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact Submodule.subset_span ⟨e.val,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  have expand : F e = ∑ t, F e t • (Pi.single t 1 : V → ℚ) := by
    funext v
    rw [Finset.sum_apply,Finset.sum_eq_single v]
    · simp
    · intro t _ ne
      simp [Ne.symm ne]
    simp
  rw [expand]
  apply Submodule.sum_mem
  intro t _
  by_cases ht : t ∈ live T
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨P.atEdge ⟨t,ht⟩,Set.mem_range_self _⟩,piv ⟨t,ht⟩⟩
  have off (v : V) : t ∉ T.P v := fun h ↦ ht (T.active h)
  have zero : F e t = 0 := by simp [F,chart,column,term,mark,off]
  rw [zero,zero_smul]
  exact Submodule.zero_mem _

end GroupOptimization.GeneralDeltaIP.ForestLift
