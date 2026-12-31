import GeneralDeltaIP.RestrictionMinor.Pivot

/-! # Bounding a minor when all other rows are integral combinations

On the selected columns the full row set factors through the retained
rows. Extend these columns to a full pivot and factor out the retained
minor, padding it by the identity on the new columns.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {N d : ℕ}

private theorem factor_dvd {R : Type} [Fintype R] [DecidableEq R]
    (P : Matrix (J ⊕ R) J ℤ) (B : Matrix J J ℤ) (C : Matrix (J ⊕ R) R ℤ) :
    B.det ∣ (fromCols (P * B) C).det := by
  have eq : fromCols (P * B) C =
      fromCols P C * fromBlocks B 0 0 (1 : Matrix R R ℤ) := by
    ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [eq, det_mul, det_fromBlocks_zero₁₂, det_one, mul_one]
  exact dvd_mul_left _ _

theorem restriction_minor (A : Matrix I (Fin N) ℤ) (h : MaxMinors A d)
    (f : J ↪ I) (K : J → Fin N) (P : Matrix I J ℤ)
    (eq : A.submatrix id K = P * A.submatrix f K) : (A.submatrix f K).det.natAbs ≤ d := by
  classical
  by_cases hk : (A.submatrix f K).det = 0
  · simp [hk]
  let R := {i : I // i ∉ Set.range f}
  let e : J ⊕ R ≃ I :=
    ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl R)).trans
      (Equiv.sumCompl (fun i ↦ i ∈ Set.range f))
  obtain ⟨L, hl⟩ := RestrictionMinor.extend A h e K hk
  have bound : (A.submatrix e (Sum.elim K L)).det.natAbs ≤ d := by
    have hb := h.bound (Sum.elim K L ∘ e.symm)
    rw [← det_submatrix_equiv_self e] at hb
    simpa only [submatrix_submatrix, Function.id_comp, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id] using hb
  have div : (A.submatrix f K).det ∣ (A.submatrix e (Sum.elim K L)).det := by
    have he : A.submatrix e (Sum.elim K L) =
        fromCols (P.submatrix e id * A.submatrix f K) (A.submatrix e L) := by
      ext i (j | j)
      · exact congrFun (congrFun eq (e i)) j
      · rfl
    rw [he]
    exact factor_dvd _ _ _
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) (Int.natAbs_dvd_natAbs.mpr div)).trans bound

end GroupOptimization.GeneralDeltaIP.Gain
