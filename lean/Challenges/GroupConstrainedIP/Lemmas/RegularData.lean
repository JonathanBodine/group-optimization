module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Normalization and unit entries in Theorem 1.6 and Section 12
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Regular

open Polyhedra Matrix

variable {p n : ℕ}

/-- For the row basis B selected by r, compute AB⁻¹ in Theorem 1.6 and Lemma 12.1. -/
noncomputable def normalize (A : Mat ℚ p n) (r : Fin n → Fin p) : Mat ℚ p n :=
  A * (A.submatrix r id)⁻¹

/-- The matrix T₀ of Theorem 1.6 keeps just the entries of magnitude one. -/
def unitPart (M : Mat ℚ p n) : Mat ℚ p n :=
  fun i j ↦ if |M i j| = 1 then M i j else 0

end GroupOptimization.Regular
