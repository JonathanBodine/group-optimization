import GeneralDeltaIP.GainRows.Pivot
import GeneralDeltaIP.ScaledChart.Results

/-! # Appending bounded gain rows to the original equations -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Submodule Saturation Intersection

variable {N h : ℕ} {R U : Submodule ℚ (Fin N → ℚ)}

private theorem extended_pivot {r : ℕ} (b : Basis (Fin h) ℤ (integralPoints R))
    (B : Basis (Fin h ⊕ Fin r) ℤ (integralPoints U))
    (hb : ∀ i, (B (.inl i)).val = (b i).val) (hd : h + r = finrank ℚ U)
    (I : Fin h → Fin N) (hi : ((rows b).submatrix id I).det ≠ 0) :
    ∃ J : Fin r → Fin N, ((display B).submatrix id (Sum.elim I J)).det ≠ 0 := by
  have hp : ((display b).submatrix id I).det ≠ 0 := by
    change (((rows b).submatrix id I).map fun x ↦ (x : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hi
  rw [← decompose b B hb]
  apply extend_pivot _ _ I hp
  rw [decompose b B hb, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    display_span, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact hd

theorem gain_rows (b : Basis (Fin h) ℤ (integralPoints R)) (D C : ℕ) (hsub : R ≤ U)
    (hR : Cap.rho R ≤ D) (hU : Cap.rho U ≤ C) :
    ∃ r : ℕ, h + r = finrank ℚ U ∧ ∃ W : Matrix (Fin r) (Fin N) ℤ,
      (∀ i j, |W i j| ≤ ((C.factorial * C : ℕ) : ℤ)) ∧
      span ℚ (Set.range ((fromRows (rows b) W).map (Int.castRingHom ℚ)).row) = U ∧
      ∃ J : Fin h ⊕ Fin r → Fin N,
        ((fromRows (rows b) W).submatrix id J).det ≠ 0 ∧
        ((fromRows (rows b) W).submatrix id J).det.natAbs ≤ D * C.factorial ^ r := by
  obtain ⟨r, hd, B, hb⟩ := Intersection.extend hsub b
  obtain ⟨I, hi⟩ := attains b
  change ((rows b).submatrix id I).det.natAbs = Cap.rho R at hi
  have hn : ((rows b).submatrix id I).det ≠ 0 :=
    Int.natAbs_pos.mp (hi.symm ▸ Cap.rho_pos R)
  obtain ⟨J, hj⟩ := extended_pivot b B hb hd I hn
  obtain ⟨P, _, hbound, hp, hs⟩ := scaled_chart B (Sum.elim I J) C hU hj
  let W := P.submatrix Sum.inr id
  let A := fromRows (rows b) W
  have he : (A.submatrix id (Sum.elim I J)).det =
      ((rows b).submatrix id I).det * (C.factorial : ℤ) ^ r :=
    gain_det (rows b) P I J _ hp
  have hne : (A.submatrix id (Sum.elim I J)).det ≠ 0 := by
    rw [he]
    exact mul_ne_zero hn (pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos C).ne'))
  refine ⟨r, hd, W, fun i j ↦ hbound (.inr i) j, ?_, Sum.elim I J, hne, ?_⟩
  · apply span_of_pivot A U (Sum.elim I J) (by simpa using hd) hne
    rintro (i | i)
    · apply hsub
      rw [← display_span b]
      exact subset_span ⟨i, rfl⟩
    · rw [← hs]
      exact subset_span ⟨Sum.inr i, rfl⟩
  · change (A.submatrix id (Sum.elim I J)).det.natAbs ≤ _
    rw [he, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hi]
    exact Nat.mul_le_mul_right _ hR

theorem gainRows : GainRows := @gain_rows

end GroupOptimization.GeneralDeltaIP.Gain
