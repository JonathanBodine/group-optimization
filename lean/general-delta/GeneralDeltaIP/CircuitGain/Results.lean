import GeneralDeltaIP.CircuitGain.Expansion

/-! # Reading the enlarged determinant in the original row order -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupConstrainedIP MinorBounds RowBound

namespace CircuitGain

variable {N h d : ℕ}

/-- The expansion places the new row first. The pricing input places it last. -/
private def order (h : ℕ) : Fin h ⊕ Fin 1 ≃ Fin (h + 1) where
  toFun := Sum.elim Fin.succ (fun _ ↦ 0)
  invFun := Fin.cons (.inr 0) Sum.inl
  left_inv := by
    rintro (i | i)
    · simp
    · simp [Subsingleton.elim i 0]
  right_inv := by
    intro i
    cases i using Fin.cases <;> simp

theorem minor (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ)
    (J : Fin (h + 1) → Fin N) :
    magn (prepend Tᵀ (W 0)) J =
      ((fromRows T W).submatrix id (J ∘ order h)).det.natAbs := by
  let A := (prepend Tᵀ (W 0)).submatrix J id
  have he : Aᵀ.submatrix (order h) (order h) = (fromRows T W).submatrix id (J ∘ order h) := by
    ext i j
    cases i with
    | inl i => exact prepend_col Tᵀ (W 0) _ i
    | inr i => rw [Subsingleton.elim i 0]; rfl
  change A.det.natAbs = _
  rw [← det_transpose A, ← det_submatrix_equiv_self (order h), he]

/-- The determinant estimate itself needs only independent rows.
Total unimodularity is useful later for conformal steps in a unit box. -/
theorem bound (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin 1) (Fin N) ℤ)
    (ht : LinearIndependent ℚ (overQ T).row)
    (hd : ∀ J, ((fromRows T W).submatrix id J).det.natAbs ≤ d)
    (q : Fin N → ℤ) (hq : Circuits.Circuit (Circuits.null T) q) :
    |W 0 ⬝ᵥ q| ≤ (d : ℤ) := by
  obtain ⟨J, hj⟩ := evaluation ht hq (W 0)
  rw [minor T W J] at hj
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact hj.trans (hd _)

end CircuitGain

theorem circuitGainBound : CircuitGainBound := by
  intro N h d T W
  exact CircuitGain.bound T W

end GroupOptimization.GeneralDeltaIP.Gain
