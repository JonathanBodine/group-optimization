import TrimodularIP.Representatives.K4

/-! # Signed quotient coordinates in Appendix B.1, Lemma 4.4 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Circuits

/-- Basis (x,y,b), column order (a,b,e₁,x,y,e₂). The auxiliary
columns are reoriented while the two distinguished edges retain their signs. -/
def signedK4 (ε τ₁ τ₂ : ℤ) : Matrix (Fin 3) (Fin 6) ℤ :=
  !![ε,0,1,1,0,0; ε,0,0,0,1,1; ε,1,τ₁,0,0,τ₂]

variable {ε τ₁ τ₂ : ℤ}

/-- Minors in the column orders (e₁,y,a) and (x,e₂,a). -/
theorem signedK4_minors (ε τ₁ τ₂ : ℤ) :
    ((signedK4 ε τ₁ τ₂).submatrix id ![2,4,0]).det = ε * (1 - τ₁) ∧
    ((signedK4 ε τ₁ τ₂).submatrix id ![3,5,0]).det = ε * (1 - τ₂) := by
  constructor <;> simp [det_fin_three, signedK4] <;> ring

theorem signedK4_signs (hε : |ε| = 1) (h₁ : |τ₁| = 1) (h₂ : |τ₂| = 1)
    (hb₁ : |((signedK4 ε τ₁ τ₂).submatrix id ![2,4,0]).det| ≤ 1)
    (hb₂ : |((signedK4 ε τ₁ τ₂).submatrix id ![3,5,0]).det| ≤ 1) :
    τ₁ = 1 ∧ τ₂ = 1 := by
  obtain ⟨he, hf⟩ := signedK4_minors ε τ₁ τ₂
  rw [he, abs_mul, hε, one_mul] at hb₁
  rw [hf, abs_mul, hε, one_mul] at hb₂
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at h₁ h₂
  rw [abs_le] at hb₁ hb₂
  omega

theorem signedK4_tu (hε : |ε| = 1) (h₁ : |τ₁| = 1) (h₂ : |τ₂| = 1)
    (ht : (signedK4 ε τ₁ τ₂).IsTotallyUnimodular) :
    τ₁ = 1 ∧ τ₂ = 1 := by
  have hb (f : Fin 3 → Fin 6) : |((signedK4 ε τ₁ τ₂).submatrix id f).det| ≤ 1 := by
    obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff_fintype _).mp ht (Fin 3) id f
    rw [← hs]
    cases s <;> decide
  exact signedK4_signs hε h₁ h₂ (hb _) (hb _)

/-- With a,b,c fixed the three remaining coefficients are forced,
and conversely every such choice gives a dependence. -/
theorem signedK4_kernel (ε : ℤ) (a b c u₁ u₂ u₃ : ℝ) :
    ![a,b,c,u₁,u₂,u₃] ∈ null (signedK4 ε 1 1) ↔
      u₁ = -(c + ε * a) ∧ u₃ = -(c + ε * a + b) ∧ u₂ = c + b := by
  rw [null, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    simp [signedK4, realMat, mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁ h₂
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext j
    fin_cases j <;> simp [signedK4, realMat, mulVec, dotProduct, Fin.sum_univ_succ]
    ring

/-- In the positive orientation the free parameter is c. In the
negative orientation it is c' = c - a = -u₁. The changes of order
and sign of the four corners are fixed for the entire kernel. -/
theorem signedK4_corners (hε : |ε| = 1) (a b c u₁ u₂ u₃ : ℝ) :
    ![a,b,c,u₁,u₂,u₃] ∈ null (signedK4 ε 1 1) ↔
      let t := if ε = 1 then c else c - a
      if ε = 1 then
        c = t ∧ -u₁ = t + a ∧ u₂ = t + b ∧ -u₃ = t + a + b
      else
        -u₁ = t ∧ c = t + a ∧ -u₃ = t + b ∧ u₂ = t + a + b := by
  rw [signedK4_kernel]
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hε with rfl | rfl <;>
    norm_num <;> constructor <;> intro h <;> repeat' first | constructor | linarith

end GroupOptimization.TrimodularIP.Representatives
