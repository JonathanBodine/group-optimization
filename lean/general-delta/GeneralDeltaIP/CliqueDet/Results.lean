import GeneralDeltaChallenges.CliquePattern

/-! # Determinants of the staircase and bordered chart patterns -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix

theorem stepDet : StepDet := by
  intro n d f
  induction n with
  | zero => simp [stepMatrix]
  | succ n ih =>
    let A := stepMatrix (n + 2) d f
    let B := A.updateRow 0 (A 0 + (-1 : ℚ) • A (Fin.succ 0))
    have detB : B.det = A.det := A.det_updateRow_add_smul_self (by simp) _
    have tail : B.submatrix Fin.succ Fin.succ = stepMatrix (n + 1) d f := by
      ext i j
      simp [B, updateRow_apply, A, stepMatrix]
    change A.det = _
    rw [← detB, det_succ_row_zero, Finset.sum_eq_single 0]
    · rw [Fin.succAbove_zero, tail, ih]
      have first : B 0 0 = d - f := by
        simp [B, updateRow_apply, A, stepMatrix, sub_eq_add_neg]
      rw [first, Fin.val_zero, pow_zero, pow_succ (d - f)]
      ring
    · intro j _ hj
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      have hj' : (1 : Fin (n + 2)) ≤ j.succ := by
        change (1 : ℕ) ≤ j.val + 1
        exact Nat.succ_pos _
      simp [B, updateRow_apply, A, stepMatrix, hj']
    · simp

theorem borderDet : BorderDet := by
  intro n s u v w d hv hw
  let S : Matrix Unit Unit ℚ := of fun _ _ ↦ s
  let U : Matrix Unit (Fin (n + 1)) ℚ := of fun _ _ ↦ u
  let V : Matrix (Fin (n + 1)) Unit ℚ := of fun _ _ ↦ v
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := of fun i j ↦ if i = j then w else d
  -- Subtract d/v times the first column from every remaining column.
  let R : Matrix Unit (Fin (n + 1)) ℚ := of fun _ _ ↦ -(d / v)
  -- Scale the first row by w-d and clear its remaining entries.
  let L : Matrix Unit (Fin (n + 1)) ℚ := of fun _ _ ↦ s * (d / v) - u
  let T : Matrix Unit Unit ℚ := of fun _ _ ↦ w - d
  have diag : V * R + W = (w - d) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) := by
    ext i j
    by_cases h : i = j <;> simp [V, R, W, Matrix.mul_apply, h] <;>
      field_simp <;> ring
  have clear :
      T * (S * R + U) + L * ((w - d) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_one]
    ext i j
    simp [T, S, U, R, L, Matrix.mul_apply]
    ring
  have entry : (T * S + L * V).det = s * (w - d) + (n + 1 : ℚ) * (s * d - u * v) := by
    rw [det_unique]
    simp [T, S, L, V, Matrix.mul_apply]
    field_simp
  have elim := det_mul (fromBlocks T L 0 1) (fromBlocks S U V W * fromBlocks 1 R 0 1)
  rw [det_mul (fromBlocks S U V W), det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
      det_one, det_one, det_unique T, fromBlocks_multiply S, fromBlocks_multiply] at elim
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, mul_one, diag, clear, det_fromBlocks_zero₁₂, entry, det_smul,
    Fintype.card_fin, det_one] at elim
  change _ = (w - d) * (fromBlocks S U V W).det at elim
  apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
  change (w - d) * (fromBlocks S U V W).det = _
  rw [← elim, pow_succ]
  ring

end GroupOptimization.GeneralDeltaIP.Clique
