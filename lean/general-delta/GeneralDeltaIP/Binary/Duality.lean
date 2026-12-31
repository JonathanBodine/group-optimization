import GeneralDeltaChallenges.Binary
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Perpendiculars and distance

The dot product is nondegenerate even when a nonzero word can be orthogonal
to itself. This is the duality calculation of fact a590f58fcafc01a3.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι : Type} [Field K] [Fintype ι]

theorem mem_dual {x : ι → K} {U : Submodule K (ι → K)} :
    x ∈ dual U ↔ ∀ y ∈ U, y ⬝ᵥ x = 0 := Iff.rfl

private theorem dot_nondegenerate :
    (dotProductBilin K K : LinearMap.BilinForm K (ι → K)).Nondegenerate := by
  constructor
  · exact fun x hx => dotProduct_eq_zero x hx
  · intro x hx
    exact dotProduct_eq_zero x fun y => (dotProduct_comm x y).trans (hx y)

variable (U V : Submodule K (ι → K))

theorem finrank_dual : finrank K (dual U) = Fintype.card ι - finrank K U := by
  rw [dual, LinearMap.BilinForm.finrank_orthogonal dot_nondegenerate, finrank_pi]

theorem finrank_add_finrank_dual : finrank K U + finrank K (dual U) = Fintype.card ι := by
  have h := U.finrank_le
  rw [finrank_pi] at h
  rw [finrank_dual, Nat.add_sub_of_le h]

@[simp] theorem dual_dual : dual (dual U) = U := by
  apply LinearMap.BilinForm.orthogonal_orthogonal dot_nondegenerate
  exact fun x y h => (dotProduct_comm y x).trans h

theorem dual_antitone : Antitone (dual (K := K) (ι := ι)) := by
  intro U V h x hx
  exact mem_dual.mpr fun y hy => mem_dual.mp hx _ (h hy)

theorem dual_le_dual_iff : dual U ≤ dual V ↔ V ≤ U := by
  refine ⟨fun h => ?_, fun h => dual_antitone h⟩
  simpa using dual_antitone h

theorem dual_sup : dual (U ⊔ V) = dual U ⊓ dual V := by
  apply le_antisymm (le_inf (dual_antitone le_sup_left) (dual_antitone le_sup_right))
  rw [← dual_le_dual_iff, dual_dual]
  apply sup_le
  · simpa using dual_antitone (inf_le_left : dual U ⊓ dual V ≤ dual U)
  · simpa using dual_antitone (inf_le_right : dual U ⊓ dual V ≤ dual V)

theorem dual_inf : dual (U ⊓ V) = dual U ⊔ dual V := by
  simpa using (congrArg dual (dual_sup (dual U) (dual V))).symm

/-- A subtraction-free form of the dual intersection dimension formula. -/
theorem finrank_dual_inf_dual :
    finrank K ↥(dual U ⊓ dual V) + finrank K U + finrank K V =
      Fintype.card ι + finrank K ↥(U ⊓ V) := by
  rw [← dual_sup]
  have := finrank_add_finrank_dual (U ⊔ V)
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

@[simp] theorem distance_dual : distance (dual U) (dual V) = distance U V := by
  have := finrank_add_finrank_dual U
  have := finrank_add_finrank_dual V
  have := finrank_dual_inf_dual U V
  unfold distance
  omega

end GroupOptimization.GeneralDeltaIP.Binary
