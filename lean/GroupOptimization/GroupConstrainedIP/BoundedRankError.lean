import GroupOptimization.GroupConstrainedIP.Lemmas.RegularRowMatroids

/-!
# Theorem 1.6. A TU matrix and an error of bounded rank
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open Polyhedra Regular

/-- Theorem 1.6 (A TU matrix and an error of bounded rank).
For any row basis B of a full-column-rank integral matrix with regular row matroid, retaining the
unit entries of AB⁻¹ gives a TU matrix T₀. The error has rank at most θ − 1. The nonzero
determinant of the selected basis witnesses full column rank. -/
theorem boundedRankError {p n : ℕ} (A : Mat ℤ p n)
    (h : RegularRows (overQ A)) (r : Fin n → Fin p)
    (hr : (A.submatrix r id).det ≠ 0) :
    let M := normalize (overQ A) r
    (unitPart M).IsTotallyUnimodular ∧ (M - unitPart M).rank ≤ (integerMagnitudes A).card - 1 := by
  have hn : minor (overQ A) r ≠ 0 := by
    change ((A.submatrix r id).map fun x ↦ (x : ℚ)).det ≠ 0
    rwa [← Int.cast_det, Int.cast_ne_zero]
  obtain ⟨ht,u,t,hs⟩ := (scalingTest.1 (overQ A) r hn).mp h
  obtain ⟨_,_,hTU⟩ := blockStructure A r h hr u t hs ht
  have sc : Scalable (normalize (overQ A) r) := ⟨_,u,t,ht,hs⟩
  have hk := (scaled_rank sc (normalize_rows hn)).trans (magnitudes_normalize_le hn)
  change _ ≤ (magnitudes (A.map fun z ↦ (z : ℚ))).card at hk
  rw [integer_count] at hk
  refine ⟨?_,Nat.le_sub_of_add_le hk⟩
  convert tu_rat hTU using 1
  ext i j
  exact unitPart_cast_sign _ i j

end GroupConstrainedIP

end GroupOptimization
