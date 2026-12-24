import TrimodularIP.Rounding.ThirdLattice

/-! # Clearing vertex denominators in the lattice basis of Lemma 8.1 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sixfold

open Matrix Circuits
open scoped Classical

variable {n : ℕ} {x : Fin n → ℝ} {b : Fin n → ℤ}

/-- For an integral row basis of determinant magnitude at most three,
the absolute determinant divides six. Apply the scaled inverse of §3. -/
theorem integralSix {Q : Matrix (Fin n) (Fin n) ℤ}
    (hn : Q.det ≠ 0) (hd : |Q.det| ≤ 3) (he : realMat Q *ᵥ x = realVec b) :
    ∃ z : Fin n → ℤ, realVec z = (6 : ℝ) • x := by
  have hdiv : |Q.det| ∣ (6 : ℤ) := by
    have hpos := abs_pos.mpr hn
    interval_cases |Q.det| <;> norm_num
  obtain ⟨k,hk⟩ := hdiv
  obtain ⟨C,_,hc⟩ := scaledInverse hn (p := |Q.det|) rfl
  have hcast : (6 : ℝ) = k * (|Q.det| : ℤ) := by rw [mul_comm]; exact_mod_cast hk
  have hv : realVec (C *ᵥ b) = ((|Q.det| : ℤ) : ℝ) • x := by
    rw [realVec_mulVec,hc,← he,smul_mulVec,mulVec_mulVec,
      nonsing_inv_mul _ (det_isUnit hn),one_mulVec]
  refine ⟨k • (C *ᵥ b),?_⟩
  rw [hcast,mul_smul,← hv]
  ext i
  simp

/-- In the basis of the congruence kernel the active equations are integral.
After clearing denominators, map back by the same integral basis. -/
theorem latticeSix {M : Matrix (Fin n) (Fin n) ℝ} {g : Fin n → ℤ}
    (hg : ThirdRows M g) (hne : M.det ≠ 0) (hdet : |M.det| ≤ 1)
    (hb : M *ᵥ x = realVec b) :
    ∃ v : Fin n → ℤ, realVec v = (6 : ℝ) • x := by
  obtain ⟨B,hd,_,hB⟩ := thirdBasis g
  obtain ⟨Q,hQ⟩ := thirdMatrix (B := B) hg (fun z ↦ (hB _).mp ⟨z,rfl⟩)
  have hn : B.det ≠ 0 := by omega
  have hq : Q.det ≠ 0 := by
    have h := mul_ne_zero hne (det_isUnit hn).ne_zero
    rw [← det_mul,← hQ,realMat_det] at h
    exact_mod_cast h
  have hsmall : |Q.det| ≤ 3 := thirdMinor hQ hd id hdet
  let y := (realMat B)⁻¹ *ᵥ x
  have hy : realMat B *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec,mul_nonsing_inv _ (det_isUnit hn),one_mulVec]
  have he : realMat Q *ᵥ y = realVec b := by
    rw [hQ,← mulVec_mulVec,hy,hb]
  obtain ⟨z,hz⟩ := integralSix hq hsmall he
  exact ⟨B *ᵥ z,by rw [realVec_mulVec,hz,mulVec_smul,hy]⟩

end GroupOptimization.TrimodularIP.Sixfold
