import GeneralDeltaChallenges.Parallel

/-! # Pulling a separating set back along any map of columns

To test a real kernel vector in the old coordinates, sum its entries
over each fiber. Keeping just the preimage of a block commutes with
these sums. No injectivity or surjectivity is required.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Gain

variable {N n h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)}

private theorem read_mul (T : Matrix (Fin h) (Fin N) ℤ) (π : Fin n → Fin N)
    (x : Fin n → ℝ) :
    realMatrix (T.submatrix id π) *ᵥ x =
      realMatrix T *ᵥ (fun j ↦ ∑ i ∈ univ.filter (fun i ↦ π i = j), x i) := by
  funext r
  simp only [realMatrix, mulVec, dotProduct, Matrix.map_apply, submatrix_apply, id_eq]
  rw [← sum_fiberwise univ π]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

theorem Separable.read (sep : Separable T B) (π : Fin n → Fin N) :
    Separable (T.submatrix id π) (univ.filter fun i ↦ π i ∈ B) := by
  intro x hx
  rw [read_mul] at hx ⊢
  refine Eq.trans (congrArg (realMatrix T *ᵥ ·) ?_) (sep _ hx)
  funext j
  by_cases hj : j ∈ B
  · rw [ite_eq_left hj]
    exact sum_congr rfl fun i hi ↦ by simp [(mem_filter.mp hi).2, hj]
  rw [ite_eq_right hj]
  exact sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2, hj]

theorem Separable.sign (sep : Separable T B) (s : Fin N → ℤ) :
    Separable (signedCols T s) B := by
  have mul (x : Fin N → ℝ) :
      realMatrix (signedCols T s) *ᵥ x = realMatrix T *ᵥ (realGain s * x) := by
    ext r
    simp [realMatrix, signedCols, realGain, mulVec, dotProduct, mul_assoc]
  intro x hx
  rw [mul] at hx ⊢
  refine Eq.trans (congrArg (realMatrix T *ᵥ ·) ?_) (sep _ hx)
  funext i
  by_cases hi : i ∈ B <;> simp [hi]

end GroupOptimization.GeneralDeltaIP.Flow
