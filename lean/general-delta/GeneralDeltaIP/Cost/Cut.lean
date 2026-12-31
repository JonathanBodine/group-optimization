import GeneralDeltaIP.Cost.Basic
import GeneralDeltaIP.Descent.Basic

/-! # The cost across a cut

Intersecting a pair of independent products separates exactly. Without
independence, cutting the overlap into its section and opposite projection
still gives a lower bound for the cost.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module

variable {K ι : Type} [Field K] [Fintype ι]

theorem codimSum_cutSum (X : Set ι)
    (A B : Submodule K (X → K)) (C D : Submodule K (↥(Xᶜ) → K)) :
    codimSum (cutSum X A C) (cutSum X B D) = codimSum A B + codimSum C D := by
  classical
  have he : cutSum X A C ⊓ cutSum X B D = cutSum X (A ⊓ B) (C ⊓ D) := by
    ext x
    simp only [Submodule.mem_inf, mem_cutSum]
    tauto
  have h := codimSum_add_twice_finrank_inf (cutSum X A C) (cutSum X B D)
  rw [he, finrank_cutSum, finrank_cutSum, finrank_cutSum] at h
  have := codimSum_add_twice_finrank_inf A B
  have := codimSum_add_twice_finrank_inf C D
  omega

variable (U R : Submodule K (ι → K)) (X : Set ι)

theorem codimSum_section_project_le :
    codimSum (sectionSpace U X) (sectionSpace R X) +
      codimSum (project U Xᶜ) (project R Xᶜ) ≤ codimSum U R := by
  classical
  have := Submodule.finrank_mono
    (show sectionSpace (U ⊓ R) X ≤ sectionSpace U X ⊓ sectionSpace R X from
      le_inf (sectionSpace_mono inf_le_left _) (sectionSpace_mono inf_le_right _))
  have := Submodule.finrank_mono
    (show project (U ⊓ R) Xᶜ ≤ project U Xᶜ ⊓ project R Xᶜ from
      le_inf (project_mono inf_le_left _) (project_mono inf_le_right _))
  have := finrank_sectionSpace_add_finrank_project U X
  have := finrank_sectionSpace_add_finrank_project R X
  have := finrank_sectionSpace_add_finrank_project (U ⊓ R) X
  have := codimSum_add_twice_finrank_inf U R
  have := codimSum_add_twice_finrank_inf (sectionSpace U X) (sectionSpace R X)
  have := codimSum_add_twice_finrank_inf (project U Xᶜ) (project R Xᶜ)
  omega

theorem codimSum_section_project :
    codimSum (sectionSpace U X) (project U X) = cutOrder U X := by
  rw [codimSum_of_le (sectionSpace_le_project U X),
    ← cutOrder_add_finrank_sectionSpace U X, Nat.add_sub_cancel]

theorem codimSum_cutSum_project :
    codimSum U (cutSum X (project U X) (project U Xᶜ)) = cutOrder U X := by
  rw [codimSum_of_le (le_cutSum_project U X), finrank_cutSum, cutOrder]

theorem codimSum_cutSum_section :
    codimSum U (cutSum X (sectionSpace U X) (sectionSpace U Xᶜ)) = cutOrder U X := by
  rw [codimSum_comm, codimSum_of_le (cutSum_sectionSpace_le U X), finrank_cutSum]
  have := finrank_sectionSpace_add_finrank_project U X
  have h := cutOrder_add_finrank_sectionSpace U Xᶜ
  rw [cutOrder_compl] at h
  omega

/-- The mixed product and the input each contain the two sections at
codimension equal to the order of the cut. -/
theorem codimSum_cutSum_project_section_le :
    codimSum U (cutSum X (project U X) (sectionSpace U Xᶜ)) ≤ 2 * cutOrder U X := by
  apply (codimSum_triangle U (cutSum X (sectionSpace U X) (sectionSpace U Xᶜ)) _).trans
  rw [codimSum_cutSum_section, codimSum_cutSum, codimSum_section_project,
    codimSum_self, add_zero, two_mul]

theorem cutOrder_le_add_codimSums :
    cutOrder R X ≤ cutOrder U X + codimSum (sectionSpace U X) (sectionSpace R X) +
      codimSum (project U X) (project R X) := by
  classical
  have h := codimSum_triangle (sectionSpace R X) (sectionSpace U X) (project R X)
  rw [codimSum_section_project, codimSum_comm (sectionSpace R X)] at h
  have hp := codimSum_triangle (sectionSpace U X) (project U X) (project R X)
  rw [codimSum_section_project] at hp
  omega

end GroupOptimization.GeneralDeltaIP.Binary
