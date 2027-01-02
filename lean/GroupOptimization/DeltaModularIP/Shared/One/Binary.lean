import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Gap

/-! # Rank agreement and the case of a binary zero cut -/

namespace GroupOptimization.DeltaModularIP.Shared.One

open Binary Replication Saturation Cap Module

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (X : Set ι)

/-- The dimensions of both binary spaces lie in the closed interval
between the two rational dimensions. -/
theorem order_le : cutOrder (modTwo L) X ≤ cutOrder L X := by
  have := cutOrder_add_finrank_sectionSpace L X
  have := cutOrder_add_finrank_sectionSpace (modTwo L) X
  have := finrank_sectionSpace_modTwo_ge L X
  have := finrank_project_modTwo_le L X
  omega

theorem exact_of_order_eq (he : cutOrder (modTwo L) X = cutOrder L X) :
    sectionSpace (modTwo L) X = modTwo (sectionSpace L X) ∧
    project (modTwo L) X = modTwo (project L X) := by
  classical
  have := cutOrder_add_finrank_sectionSpace L X
  have := cutOrder_add_finrank_sectionSpace (modTwo L) X
  have := finrank_sectionSpace_modTwo_ge L X
  have := finrank_project_modTwo_le L X
  refine ⟨(Submodule.eq_of_le_of_finrank_eq (modTwo_sectionSpace_le L X) ?_).symm,
    (project_modTwo_eq_iff L X).mpr (by omega)⟩
  rw [finrank_modTwo]
  omega

end GroupOptimization.DeltaModularIP.Shared.One

/-! # Restoring a binary shore through one marker

After clearing a private basis, the projection has one dimension left.
One old label reads that dimension. Matching it with the augmented shore
recovers the original words, including every label on the private side.
-/

set_option autoImplicit false

