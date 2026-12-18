import GroupOptimization.Affine.Pairs

/-!
# Extracting the rank-one fractional term

Paper II, Claim I.B. Pivot at any nonintegral entry of the normalized
matrix. The column and signed row at that pivot give both vectors and
the pivot coordinate of the row is positive one.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra IP

variable {ι κ : Type} {a h d : ℤ} {Y T U : Matrix ι κ ℤ} {i : ι} {j : κ}

/-- Normalize a ternary pivot row so its chosen coordinate is one. -/
def signedRow (U : Matrix ι κ ℤ) (i : ι) (j : κ) : κ → ℤ := U i j • U i

theorem Cross.pivot (hc : Cross U) (hu : Ternary U) (hp : U i j ≠ 0) :
    |U i j| = 1 ∧ signedRow U i j j = 1 ∧
    (∀ l, |signedRow U i j l| ≤ 1) ∧ U = vecMulVec (U.col j) (signedRow U i j) := by
  have he : |U i j| = 1 := le_antisymm (hu _ _) (Int.add_one_le_of_lt (abs_pos.mpr hp))
  have hm : U i j * U i j = 1 := by
    rcases eq_or_eq_neg_of_abs_eq he with h|h <;> simp [h]
  refine ⟨he,hm,fun l ↦ ?_,Matrix.ext fun x y ↦ ?_⟩
  · change |U i j * U i l| ≤ 1
    rw [abs_mul,he,one_mul]
    exact hu _ _
  · change U x y = U x j * (U i j * U i y)
    rw [mul_left_comm, hc x j i y, mul_left_comm, hm, mul_one]

theorem tu_all (ht : TotallyUnimodular T) : AllMinors T 1 := by
  intro k f g
  have h := tu_minor ht f g
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

end GroupOptimization.Affine
