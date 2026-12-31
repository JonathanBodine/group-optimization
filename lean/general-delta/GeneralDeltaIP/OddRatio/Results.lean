import GeneralDeltaChallenges.OddPivot
import GeneralDeltaIP.Cap.Presentation

/-! # Ratios of normalized minors in a rational pivot chart -/

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Matrix Cap GroupConstrainedIP

variable {r n : ℕ}

private theorem cast_minor (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :
    ((H.submatrix id I).det : ℚ) = ((overQ H).submatrix id I).det :=
  Int.cast_det _

theorem valid_iff (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :
    valid H I ↔ normalized H I ≠ 0 := by
  rw [valid,← cast_minor,Int.cast_ne_zero,normalized_ne_zero_iff,magnitude,Int.natAbs_ne_zero]

private theorem replacement (M : Matrix (Fin r) (Fin n) ℚ) (I : Fin r → Fin n)
    (i : Fin r) (j : Fin n) :
    ((M.submatrix id I).adjugate * M) i j =
      (M.submatrix id (Function.update I i j)).det := by
  let B := M.submatrix id I
  have he : B.updateCol i (M.col j) = M.submatrix id (Function.update I i j) := by
    ext k l
    simp only [updateCol_apply,B,submatrix_apply,Function.update_apply,id_eq,col_apply]
    split <;> rfl
  change (B.adjugate *ᵥ M.col j) i = _
  rw [← cramer_eq_adjugate_mulVec,cramer_apply,he]

theorem ratio : Ratio := by
  intro r n H I ok
  have nz := (valid_iff H I).mp ok
  refine ⟨nz,?_⟩
  intro i j
  let q := chart H I i j
  let J := Function.update I i j
  have rat : ((H.submatrix id I).det : ℚ) * q = (H.submatrix id J).det := by
    unfold q J
    rw [cast_minor,cast_minor,chart,inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,
      Matrix.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ok,one_mul,replacement]
  have den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have num : (q.num : ℚ) = q * q.den := (div_eq_iff den).mp (Rat.num_div_den q)
  have integral : (H.submatrix id I).det * q.num = (H.submatrix id J).det * (q.den : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,num,← mul_assoc,rat]
  have mag : magnitude H I ≠ 0 := (normalized_ne_zero_iff H I).mp nz
  have pos : 0 < content H := Nat.pos_of_ne_zero
    (left_ne_zero_of_mul (show content H * normalized H I ≠ 0 by
      rwa [content_mul_normalized]))
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [← mul_assoc,← mul_assoc,content_mul_normalized,content_mul_normalized]
  simpa only [magnitude,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs integral

end GroupOptimization.GeneralDeltaIP.OddPivot
