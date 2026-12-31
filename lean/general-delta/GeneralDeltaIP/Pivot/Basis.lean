import GeneralDeltaChallenges.Pivot
import GroupOptimization.GroupConstrainedIP.Lemmas.BasisMinors
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassInverse

/-!
# Pivot rows and the scaled residual matrix

Use Paper II's greedy order and signed adjugate as in its proof of strict
modularity. In the general case the new coordinates need not be integral.
Multiplying by the absolute determinant clears every denominator.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot

open Matrix Polyhedra IP GroupConstrainedIP

variable {I : Instance} {Δ : ℕ} (h : I.Promised Δ)

def rows : Fin I.n → Fin I.m := Greedy.order (overQ I.A) ∅ h.1

def block : Mat ℤ I.n I.n := I.A.submatrix (rows h) id

def selector : Mat ℤ I.n I.m := (1 : Mat ℤ I.m I.m).submatrix (rows h) id

theorem rows_injective : Function.Injective (rows h) :=
  (Greedy.order_spec _ _ h.1).2.injective.of_comp

theorem block_eq : block h = selector h * I.A := by
  unfold selector
  have he := Matrix.submatrix_mul (1 : Mat ℤ I.m I.m) I.A (rows h) id id Function.bijective_id
  rw [Matrix.one_mul, submatrix_id_id] at he
  exact he

theorem nonsingular : (block h).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℚ), IP.Lattice.Inverse.detCast, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ h.1).2

theorem det_le : (block h).det.natAbs ≤ Δ := h.2 (rows h)

/-- The scaled defect of projecting onto the columns of the constraint
matrix using only the selected coordinates. -/
def K : Mat ℤ I.m I.m :=
  ((block h).det.natAbs : ℤ) • 1 - (I.A * IP.Lattice.numerator (block h)) * selector h

theorem annihilates : K h * I.A = 0 := by
  rw [K, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    ← block_eq, Matrix.mul_assoc, IP.Lattice.numerator_mul, Matrix.mul_smul,
    Matrix.mul_one, sub_self]

theorem scaled_bound (i : Fin I.m) (j : Fin I.n) :
    ((I.A * IP.Lattice.numerator (block h)) i j).natAbs ≤ Δ := by
  change (Affine.numerator I.A (rows h) i j).natAbs ≤ Δ
  rw [Affine.entry_minor, Int.natAbs_mul, ← block, Int.natAbs_sign_of_ne_zero (nonsingular h),
    one_mul]
  exact h.2 _

/-- Multiplication by the selector on the right pads missing columns with
zeros. Injectivity ensures no selected columns are added together. -/
theorem padded_bound (i j : Fin I.m) :
    (((I.A * IP.Lattice.numerator (block h)) * selector h) i j).natAbs ≤ Δ := by
  rw [Matrix.mul_apply]
  by_cases he : ∃ k, rows h k = j
  · obtain ⟨k,rfl⟩ := he
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · have hsel : selector h k (rows h k) = 1 := Matrix.one_apply_eq _
      rw [hsel, mul_one]
      exact scaled_bound h i k
    intro l _ hl
    simp [selector, (rows_injective h).ne hl]
  push Not at he
  simp [selector, he]

theorem K_bound (i j : Fin I.m) : (K h i j).natAbs ≤ 2 * Δ := by
  have hd : ((((block h).det.natAbs : ℤ) • (1 : Mat ℤ I.m I.m)) i j).natAbs ≤ Δ := by
    by_cases he : i = j
    · subst j
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.natAbs_natCast]
      exact det_le h
    simp [he]
  rw [K, Matrix.sub_apply, two_mul]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hd (padded_bound h i j))

end GroupOptimization.GeneralDeltaIP.Pivot
