module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Determinants by interpolation

For an arbitrary square rational matrix A, evaluate det(tI + A) at
n + 1 shifts larger than the sum of the absolute entries of A.
Every leading column block completed by identity columns is then
strictly column diagonally dominant. These evaluations can all use
the same pivot-free elimination program, even for singular A.
Lagrange interpolation at zero recovers the signed determinant.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Elimination

open Finset Matrix Polynomial

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)

def mass := ∑ j, ∑ i, |A i j|

def sample (k : Fin (n + 1)) := mass A + 1 + (k.val : ℚ)

def shift (k : Fin (n + 1)) := scalar (Fin n) (sample A k) + A

def ratio (k l : Fin (n + 1)) :=
  if k = l then (1 : ℚ) else (-sample A l) / (sample A k - sample A l)

theorem sample_injective : Function.Injective (sample A) := by
  intro k l h
  exact Fin.ext (Nat.cast_injective (add_left_cancel h : (k.val : ℚ) = l.val))

private theorem col_lt (k : Fin (n + 1)) (j : Fin n) :
    ∑ i ∈ univ.erase j, |A i j| < |sample A k + A j j| := by
  have h : ∑ i, |A i j| ≤ mass A :=
    single_le_sum (f := fun l ↦ ∑ i, |A i l|) (fun l _ ↦ by positivity) (mem_univ j)
  rw [← sum_erase_add _ _ (mem_univ j)] at h
  apply lt_of_lt_of_le _ (le_abs_self _)
  have h₁ := neg_le_abs (A j j)
  have h₂ : 0 ≤ (k.val : ℚ) := by positivity
  unfold sample
  linarith

private theorem normq (x : ℚ) : ‖x‖ = (↑|x| : ℝ) := by
  rw [← Rat.norm_cast_real x, Real.norm_eq_abs, Rat.cast_abs]

def completed (A : Matrix (Fin n) (Fin n) ℚ) (r : ℕ) :=
  Matrix.of fun i j ↦ if j.val < r then A i j else (1 : Matrix (Fin n) (Fin n) ℚ) i j

theorem shift_regular (k : Fin (n + 1)) :
    ∀ r ≤ n, (completed (shift A k) r).det ≠ 0 := by
  intro r _
  apply det_ne_zero_of_sum_col_lt_diag
  intro j
  by_cases hj : j.val < r
  · have hs : ∑ i ∈ univ.erase j, ‖completed (shift A k) r i j‖ =
        (↑(∑ i ∈ univ.erase j, |A i j|) : ℝ) := by
      rw [Rat.cast_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      simp [completed, hj, shift, scalar_apply, diagonal_apply, (mem_erase.mp hi).1, normq]
    rw [hs]
    simpa [completed, hj, shift, scalar_apply, normq] using
      (Rat.cast_lt (K := ℝ)).mpr (col_lt A k j)
  · rw [sum_eq_zero]
    · simp [completed, hj]
    · intro i hi
      simp [completed, hj, Matrix.one_apply, (mem_erase.mp hi).1]

private theorem basis_at_zero (k : Fin (n + 1)) :
    (Lagrange.basis univ (sample A) k).eval 0 = ∏ l, ratio A k l := by
  rw [Lagrange.basis, eval_prod, ← prod_erase (a := k) _ (show ratio A k k = 1 by simp [ratio])]
  refine prod_congr rfl fun l hl ↦ ?_
  simp [Lagrange.basisDivisor, ratio, (mem_erase.mp hl).1.symm, div_eq_inv_mul]

theorem det_interpolate :
    A.det = ∑ k, (shift A k).det * ∏ l, ratio A k l := by
  have h : (-A).charpoly.degree < ↑(univ : Finset (Fin (n + 1))).card := by
    rw [charpoly_degree_eq_dim, card_univ, Fintype.card_fin, Fintype.card_fin]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
  have he := congrArg (Polynomial.eval 0)
    (Lagrange.eq_interpolate ((sample_injective A).injOn) h)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_charpoly,
    sub_neg_eq_add, map_zero, zero_add, basis_at_zero, shift] using he

end GroupOptimization.GroupSFM.Elimination
