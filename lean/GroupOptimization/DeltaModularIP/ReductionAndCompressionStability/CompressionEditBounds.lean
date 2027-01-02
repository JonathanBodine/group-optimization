import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ElementaryEstimates

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- B.7, estimate (1). A distance bound on common labels controls every
projection rank, every cut order and the branch-width. -/
theorem compressionEditBounds [Fintype E] (X Y : BinarySpace E) (t : ℕ) (h : dist X Y ≤ t) :
    (∀ A, |(r X A : ℤ) - r Y A| ≤ t) ∧
    (∀ A, |(conn X A : ℤ) - conn Y A| ≤ 2 * (t : ℤ)) ∧
    |(branchWidth X : ℤ) - branchWidth Y| ≤ 2 * (t : ℤ) := by
  have width (U W : BinarySpace E) (bound : Binary.distance U W ≤ t) :
      Binary.branchWidth U ≤ Binary.branchWidth W + 2 * t := by
    have shift {S : Set E} {w} (h : Binary.Layout W w S) : Binary.Layout U (w + 2 * t) S := by
      have cut (A) (ha : Binary.cutOrder W A ≤ w) : Binary.cutOrder U A ≤ w + 2 * t :=
        (Binary.cutOrder_le_add_two_mul_distance U W A).trans
          (Nat.add_le_add ha (Nat.mul_le_mul_left 2 bound))
      induction h with
      | leaf size order => exact .leaf size (cut _ order)
      | fork dis _ _ order l r => exact .fork dis l r (cut _ order)
    exact Binary.branchWidth_le_of_layout (shift (Binary.branchAtMost_width W))
  rw [dist_eq] at h
  refine ⟨fun A ↦ ?_, fun A ↦ ?_, ?_⟩
  · rw [r, r, proj_eq, proj_eq, abs_le]
    have d := ((distances X Y Y A).2.2.2.1).trans h
    rw [dist_eq,proj_eq,proj_eq] at d
    have := Binary.finrank_le_finrank_add_distance (Binary.project X A) (Binary.project Y A)
    have rev := Binary.finrank_le_finrank_add_distance (Binary.project Y A) (Binary.project X A)
    rw [Binary.distance_comm] at rev
    omega
  · have c := (elementaryEstimates X Y A).2.1
    rw [dist_eq] at c
    omega
  rw [branchWidth_eq, branchWidth_eq, abs_le]
  have := width X Y h
  have := width Y X (by rwa [Binary.distance_comm])
  omega

end GroupOptimization.DeltaModularIP.Reduction
end
