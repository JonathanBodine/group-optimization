module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Lemmas.RegularData

/-!
# Theorem 1.6. A TU matrix and an error of bounded rank
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Regular

open Polyhedra Matrix Finset

variable {p n : ℕ}

/-- The cardinality of this set is θ in Theorem 1.6. Taking the image counts repeated magnitudes
once, and erasing zero discards singular selections. -/
def integerMagnitudes (A : Mat ℤ p n) : Finset ℕ :=
  (univ.image (fun r : Fin n → Fin p ↦ (A.submatrix r id).det.natAbs)).erase 0

end Regular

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
  sorry

end GroupConstrainedIP

end GroupOptimization
