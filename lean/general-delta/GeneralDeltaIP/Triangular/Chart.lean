import GeneralDeltaIP.Triangular.EvenMinor
import GeneralDeltaIP.Saturation.Chart
import GroupOptimization.Affine.Ternary

/-!
# A signed chart from full minors modulo four

Normalize on any odd minor over ℤ/4ℤ. If every even full determinant is
divisible by four, no full determinant in the chart equals the residue
two. Completing smaller minors with identity columns propagates the same
exclusion, down to the individual entries. Lifting the entries as 0 or
±1 then permits the use of `Affine.NoTwo.tu` from Paper II.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Saturation

variable {ι : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}

/-- Smaller minors inherit the exclusion, including entries. -/
theorem no_two_of_identity {T : Matrix (Fin r) ι (ZMod 4)} {I : Fin r → ι}
    (hi : T.submatrix id I = 1) (hf : ∀ J : Fin r → ι, (T.submatrix id J).det ≠ 2)
    (k : ℕ) (f : Fin k → Fin r) (g : Fin k → ι) : (T.submatrix f g).det ≠ 2 := by
  by_cases hinj : Function.Injective f
  · obtain ⟨J, hJ⟩ := exists_full_minor_eq_of_identity hi f g hinj
    rw [← hJ]
    exact hf J
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    rw [det_zero_of_row_eq hne (by ext; simp [hij])]
    decide

/-- Signed representatives of a chart over ℤ/4ℤ avoiding the residue two
on all minors give an integral TU representative. -/
theorem exists_tu_of_no_two {T : Matrix (Fin r) ι (ZMod 4)}
    (h : ∀ k (f : Fin k → Fin r) (g : Fin k → ι), (T.submatrix f g).det ≠ 2) :
    ∃ B : Matrix (Fin r) ι ℤ, B.IsTotallyUnimodular ∧ B.map (Int.castRingHom (ZMod 4)) = T := by
  have he (i : Fin r) (j : ι) : ∃ b : ℤ, |b| ≤ 1 ∧ (b : ZMod 4) = T i j := by
    have hn := h 1 (fun _ => i) (fun _ => j)
    rw [det_fin_one] at hn
    have hs : ∀ a : ZMod 4, a ≠ 2 → a = 0 ∨ a = 1 ∨ a = -1 := by decide
    rcases hs (T i j) hn with hz | hp | hm
    · exact ⟨0, by decide, by simp [hz]⟩
    · exact ⟨1, by decide, by simp [hp]⟩
    · exact ⟨-1, by decide, by simp [hm]⟩
  choose b hb heq using he
  let B := Matrix.of b
  have hB : B.map (Int.castRingHom (ZMod 4)) = T := by ext i j; exact heq i j
  refine ⟨B, Affine.NoTwo.tu ?_ hb, hB⟩
  intro k f g hdet
  apply h k f g
  have hd : ((B.submatrix f g).det : ZMod 4) = (T.submatrix f g).det := by
    rw [← hB, Int.cast_det]
    rfl
  rw [← hd]
  rcases eq_or_eq_neg_of_abs_eq hdet with hp | hm
  · rw [hp]
    decide
  · rw [hm]
    decide

private def reduceFour : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _

private theorem reduction_eq (A : Matrix (Fin r) ι ℤ) :
    (A.map (Int.castRingHom (ZMod 4))).map reduceFour = A.map (Int.castRingHom (ZMod 2)) := by
  ext i j
  change reduceFour (A i j : ZMod 4) = (A i j : ZMod 2)
  rw [map_intCast]

private theorem rowSpace_le_of_mod_four {B : Matrix (Fin r) ι ℤ}
    {P : Matrix (Fin r) (Fin r) (ZMod 4)}
    (h : B.map (Int.castRingHom (ZMod 4)) = P * A.map (Int.castRingHom (ZMod 4))) :
    Binary.rowSpace B ≤ Binary.rowSpace A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply mem_rowSpace_iff.mpr
  rw [← reduction_eq B, h, Matrix.map_mul, reduction_eq]
  exact ⟨(P.map reduceFour) i, rfl⟩

/-- Normalization by an odd full minor gives a signed TU lift with the same
binary space whenever the original full minors avoid two modulo four. -/
theorem regular_of_four_dvd {I : Fin r → ι} (hI : ¬ 2 ∣ Cap.magnitude A I)
    (h : ∀ J : Fin r → ι, (2 : ℤ) ∣ (A.submatrix id J).det → (4 : ℤ) ∣ (A.submatrix id J).det) :
    Binary.Regular (Binary.rowSpace A) := by
  let M := A.map (Int.castRingHom (ZMod 4))
  let P := M.submatrix id I
  have hd (J : Fin r → ι) : ((A.submatrix id J).det : ZMod 4) = (M.submatrix id J).det := by
    rw [Int.cast_det]
    rfl
  have odd : reduceFour P.det ≠ 0 := by
    unfold P
    rw [← hd, map_intCast, Int.cast_det]
    exact (odd_magnitude_iff A I).mp hI
  have hu : P.det * P.det = 1 ∧ P.det * 2 = 2 :=
    (by decide : ∀ d : ZMod 4, reduceFour d ≠ 0 → d * d = 1 ∧ d * 2 = 2) _ odd
  have hp : IsUnit P.det := ⟨⟨P.det, P.det, hu.1, hu.1⟩, rfl⟩
  let T := P⁻¹ * M
  have ht : T.submatrix id I = 1 := by
    unfold T
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    exact nonsing_inv_mul P hp
  have hm : M = P * T := by
    unfold T
    rw [← Matrix.mul_assoc, mul_nonsing_inv P hp, Matrix.one_mul]
  have hf (J : Fin r → ι) : (T.submatrix id J).det ≠ 2 := by
    intro he
    have hJ : ((A.submatrix id J).det : ZMod 4) = 2 := by
      rw [hd, hm, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
        det_mul, he, hu.2]
    have h2 : ((A.submatrix id J).det : ZMod 2) = 0 := by
      rw [← map_intCast reduceFour, hJ]
      decide
    have h4 := h J (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2)
    have h0 : ((A.submatrix id J).det : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by simpa using h4)
    exact (by decide : (2 : ZMod 4) ≠ 0) (hJ.symm.trans h0)
  obtain ⟨B, hB, hT⟩ := exists_tu_of_no_two (no_two_of_identity ht hf)
  refine ⟨_, B, hB, le_antisymm (rowSpace_le_of_mod_four (P := P⁻¹) hT) ?_⟩
  apply rowSpace_le_of_mod_four (P := P)
  rw [hT]
  exact hm

end GroupOptimization.GeneralDeltaIP.Triangular
