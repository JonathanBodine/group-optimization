import GeneralDeltaChallenges.CapPruneLine
import GeneralDeltaIP.Saturation.Regular

/-! # A nonintegral row in an information chart

We pivot on a minor whose normalized magnitude exceeds one. An integral
chart would make the pivot determinant divide every full determinant,
contradicting the choice of the minor.
-/

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Matrix Module Cap Saturation

variable {E : Type} [Fintype E] {r : ℕ} {A : Matrix (Fin r) E ℤ}
    {L : Submodule ℚ (E → ℚ)} {I : Fin r → E}

private theorem large_pivot (hA : Presents A L) (large : 1 < normalized A I)
    (T : Matrix (Fin r) E ℚ)
    (factor : ∀ J : Fin r → E, ((A.submatrix id J).det : ℚ) =
      (A.submatrix id I).det * (T.submatrix id J).det) :
    ¬ ∀ i e, ∃ n : ℤ, (n : ℚ) = T i e := by
  intro integral
  choose b hb using integral
  let B := Matrix.of b
  have map : B.map (Int.castRingHom ℚ) = T := by
    ext i e
    exact hb i e
  have divides : magnitude A I ∣ content A := by
    apply Finset.dvd_gcd
    intro J _
    have det : (A.submatrix id J).det = (A.submatrix id I).det * (B.submatrix id J).det := by
      apply Int.cast_injective (α := ℚ)
      rw [factor J,Int.cast_mul,Int.cast_det (B.submatrix id J),← map]
      rfl
    exact ⟨(B.submatrix id J).det.natAbs,by rw [magnitude,det,Int.natAbs_mul]; rfl⟩
  have eq := Nat.dvd_antisymm divides (content_dvd A I)
  rw [normalized,eq,Nat.div_self hA.content_pos] at large
  exact lt_irrefl _ large

theorem deviating_chart (hA : Presents A L) (large : 1 < normalized A I) :
    ∃ T : Matrix (Fin r) E ℚ, (∀ i, T.row i ∈ L) ∧
      (∀ i j, T.row i (I j) = if i = j then 1 else 0) ∧ ∃ i, Deviates (T.row i) := by
  let M := A.map (Int.castRingHom ℚ)
  let P := M.submatrix id I
  have hd (J : Fin r → E) : ((A.submatrix id J).det : ℚ) = (M.submatrix id J).det := by
    rw [Int.cast_det]
    rfl
  have hi := (normalized_ne_zero_iff A I).mp (Nat.ne_zero_of_lt large)
  have hp : IsUnit P.det := by
    rw [isUnit_iff_ne_zero,← hd I]
    exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hi)
  let T := P⁻¹ * M
  have one : T.submatrix id I = 1 := by
    unfold T
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact nonsing_inv_mul P hp
  have unit (i j) : T.row i (I j) = if i = j then 1 else 0 := by
    change T.submatrix id I i j = _
    rw [one,Matrix.one_apply]
  have factor (J : Fin r → E) : ((A.submatrix id J).det : ℚ) =
      (A.submatrix id I).det * (T.submatrix id J).det := by
    rw [hd J,hd I,← det_mul]
    have mul : P * T = M := by
      rw [show T = P⁻¹ * M from rfl,← Matrix.mul_assoc,mul_nonsing_inv P hp,Matrix.one_mul]
    have eq := congrArg (fun Z ↦ Z.submatrix id J) mul.symm
    simp only [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id] at eq
    exact congrArg Matrix.det eq
  refine ⟨T,?_,unit,?_⟩
  · intro i
    rw [← hA.2,rowSpace_eq_range]
    exact ⟨P⁻¹ i,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
  by_contra bad
  apply large_pivot hA large T factor
  intro i e
  have diag : T i (I i) = 1 := by simpa [Matrix.row] using unit i i
  by_cases zero : T i e = 0
  · exact ⟨0,by simp [zero]⟩
  by_cases pos : T i e = 1
  · exact ⟨1,by simp [pos]⟩
  by_cases neg : T i e = -1
  · exact ⟨-1,by simp [neg]⟩
  exact (bad ⟨i,e,I i,zero,by rw [Matrix.row,diag]; exact one_ne_zero,by rwa [Matrix.row,diag],
    by rwa [Matrix.row,diag]⟩).elim

end GroupOptimization.GeneralDeltaIP.CapPrune
