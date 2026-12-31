import GeneralDeltaChallenges.Complement
import GroupOptimization.TU.Basic

/-! # Factoring the scale of the added rows out of a pivot -/

namespace GroupOptimization.GeneralDeltaIP.Gain.StackedBound

open Matrix

variable {N h q r a : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {K : Matrix (Fin q) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {I : Fin q → Fin N}

private theorem scale_det :
    (diagonal (Sum.elim (fun _ : Fin h ↦ (1 : ℤ)) (fun _ : Fin r ↦ (a : ℤ)))).det =
      (a : ℤ)^r := by
  rw [det_diagonal, Fintype.prod_sum_type]
  simp

/-- On the chart pivot the lower rows are selected identity rows
scaled by a. The top rows are a restriction of the given TU matrix. -/
theorem pivot_bound (ht : T.IsTotallyUnimodular)
    (hp : K.submatrix id I = (a : ℤ) • 1)
    (hs : ∃ f : Fin r → Fin q, W = K.submatrix f id)
    (e : Fin h ⊕ Fin r → Fin q) :
    ((fromRows T W).submatrix id (I ∘ e)).det.natAbs ≤ a^r := by
  obtain ⟨f, rfl⟩ := hs
  let U := ((T.submatrix id I)ᵀ.fromCols (1 : Matrix (Fin q) (Fin q) ℤ))ᵀ
  let S := Sum.elim (fun _ : Fin h ↦ (1 : ℤ)) (fun _ : Fin r ↦ (a : ℤ))
  let B := U.submatrix (Sum.map id f) e
  have hu : U.IsTotallyUnimodular := (ht.submatrix id I).transpose.fromCols_one.transpose
  have hb : |B.det| ≤ 1 := (Polyhedra.sign_iff_abs_le _).mp
    ((isTotallyUnimodular_iff_fintype U).mp hu _ (Sum.map id f) e)
  have he : (fromRows T (K.submatrix f id)).submatrix id (I ∘ e) = diagonal S * B := by
    ext i j
    rw [diagonal_mul]
    cases i with
    | inl i =>
      change T i (I (e j)) = 1 * T i (I (e j))
      rw [one_mul]
    | inr i =>
      have hv := congrFun (congrFun hp (f i)) (e j)
      simpa [B, U, S, Matrix.one_apply, eq_comm] using hv
  have hb' : B.det.natAbs ≤ 1 := by
    rw [← Int.natCast_natAbs] at hb
    exact_mod_cast hb
  rw [he, det_mul, scale_det, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ hb').trans (Nat.mul_one _).le

end GroupOptimization.GeneralDeltaIP.Gain.StackedBound
