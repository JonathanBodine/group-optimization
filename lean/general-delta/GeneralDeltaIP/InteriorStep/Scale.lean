import GeneralDeltaChallenges.LiftInduction
import GeneralDeltaIP.ThinLift.Results

/-! # Replacing a small lift by an interior one on its support

The half-vertex construction chooses a new support and multiplies the
gain by k. Scaling it back down returns a lift on that same support.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r d k L : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem realGain_scale (k : ℕ) (p : Fin r → ℤ) :
    realGain ((k : ℤ) • p) = (k : ℝ) • realGain p := by
  ext
  simp [realGain]

theorem BoundedStack.interior (s : BoundedStack T W d) (hk : 0 < k)
    (x : Fin N → ℝ) (p : Fin r → ℤ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (2 * (k : ℝ)))
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = (L : ℝ) • realGain p) :
    ∃ (F : Finset (Fin N)) (y : Fin N → ℝ), On F y ∧
      (∀ i ∈ F, 1 / (2 * (d.factorial : ℝ)) ≤ y i ∧ y i ≤ 1 / 2) ∧
      realMatrix T *ᵥ y = 0 ∧ realMatrix W *ᵥ y = ((k * L : ℕ) : ℝ) • realGain p := by
  obtain ⟨F,y,_,hy,margin,eq⟩ := interior_of_box basicBox s.minors univ x _
    (fun i hi ↦ False.elim (hi (mem_univ i))) hk box (stacked_reading ht hw)
  refine ⟨F,y,hy,margin,split_reading ?_⟩
  rw [eq]
  funext i
  cases i <;> simp [mul_assoc]

theorem rescale {F : Finset (Fin N)} (hk : 0 < k)
    (x : Fin N → ℝ) (p : Fin r → ℤ) (hx : On F x)
    (box : ∀ i ∈ F, 1 / (2 * (d.factorial : ℝ)) ≤ x i ∧ x i ≤ 1 / 2)
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = ((k * L : ℕ) : ℝ) • realGain p) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1 / (2 * (k : ℝ))) ∧
      realMatrix T *ᵥ y = 0 ∧ realMatrix W *ᵥ y = (L : ℝ) • realGain p := by
  have pos : 0 < (k : ℝ) := by positivity
  refine ⟨(k : ℝ)⁻¹ • x,fun i hi ↦ by simp [hx i hi],?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ F
    · refine ⟨mul_nonneg (by positivity) (le_trans (by positivity) (box i hi).1),?_⟩
      calc
        _ ≤ (k : ℝ)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left (box i hi).2 (by positivity)
        _ = _ := by field_simp
    rw [Pi.smul_apply,hx i hi,smul_zero]
    exact ⟨le_rfl,by positivity⟩
  · rw [mulVec_smul,ht,smul_zero]
  rw [mulVec_smul,hw,Nat.cast_mul,mul_smul,inv_smul_smul₀ pos.ne']

end GroupOptimization.GeneralDeltaIP.Gain
