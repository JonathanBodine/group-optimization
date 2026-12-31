import GeneralDeltaIP.Cost.Cut

/-! # Local bounds for an optimal regular comparison

Keep the regular projection of the input on the chosen shore. On its
complement use first the projection, then the section of the comparison.
Optimality against these two products gives the bounds in the replacement
argument of c9bda9ed600fb6d0.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {ι : Type} [Fintype ι] {U R : Submodule (ZMod 2) (ι → ZMod 2)} {X : Set ι}

theorem codimSum_le_project_of_optimal
    (hR : Regular R) (hmin : codimSum U R = regularCost U) (hX : Regular (project U X)) :
    codimSum U R ≤ cutOrder U X + codimSum (project U Xᶜ) (project R Xᶜ) := by
  rw [hmin]
  apply (regularCost_le U (hX.cutSum (hR.project Xᶜ))).trans
  apply (codimSum_triangle U (cutSum X (project U X) (project U Xᶜ)) _).trans
  rw [codimSum_cutSum_project, codimSum_cutSum, codimSum_self, zero_add]

theorem codimSum_le_section_of_optimal
    (hR : Regular R) (hmin : codimSum U R = regularCost U) (hX : Regular (project U X)) :
    codimSum U R ≤ 2 * cutOrder U X + codimSum (sectionSpace U Xᶜ) (sectionSpace R Xᶜ) := by
  rw [hmin]
  apply (regularCost_le U (hX.cutSum (hR.sectionSpace Xᶜ))).trans
  apply (codimSum_triangle U (cutSum X (project U X) (sectionSpace U Xᶜ)) _).trans
  rw [codimSum_cutSum, codimSum_self, zero_add]
  exact Nat.add_le_add_right (codimSum_cutSum_project_section_le U X) _

theorem local_cost_bounds
    (hR : Regular R) (hmin : codimSum U R = regularCost U) (hX : Regular (project U X)) :
    codimSum (sectionSpace U X) (sectionSpace R X) ≤ cutOrder U X ∧
    codimSum (project U X) (project R X) ≤ 2 * cutOrder U X ∧
    cutOrder R X ≤ 4 * cutOrder U X := by
  have hs := (codimSum_section_project_le U R X).trans
    (codimSum_le_project_of_optimal hR hmin hX)
  have hp := (codimSum_section_project_le U R Xᶜ).trans
    (codimSum_le_section_of_optimal hR hmin hX)
  rw [compl_compl] at hp
  have := cutOrder_le_add_codimSums U R X
  omega

theorem comparisonCost : ComparisonCost := by
  refine ⟨fun U V W ↦ codimSum_triangle U V W, fun X A B C D ↦ codimSum_cutSum X A B C D,
    fun U R X ↦ codimSum_section_project_le U R X, ?_⟩
  intro ι _ U
  exact ⟨exists_min_cost U, regularDistance_le_regularCost U,
    regularCost_le_twice_regularDistance U, regularCost_le_iff U,
    fun _ _ hR hmin hX ↦ ⟨codimSum_le_project_of_optimal hR hmin hX,
      codimSum_le_section_of_optimal hR hmin hX, local_cost_bounds hR hmin hX⟩⟩

end GroupOptimization.GeneralDeltaIP.Binary
