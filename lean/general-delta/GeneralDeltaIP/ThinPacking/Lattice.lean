import GeneralDeltaChallenges.PositivePacking
import GeneralDeltaIP.ClosedGrid.Results
import GeneralDeltaIP.FlatHits.Results
import GeneralDeltaIP.Flatness.Results
import GeneralDeltaIP.ThinLift.Transfer

/-!
# A nonzero lattice gain in a small dilation

Use the class of the all-ones vector modulo three. Because the origin
is a word gain, a contraction towards zero is just a dilation. The
residue condition ensures that flatness cannot return only the origin.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}

theorem convex_lift {y : Fin r → ℝ} (inHull : y ∈ convexHull ℝ (sites T W F 1)) :
    ∃ x : Fin N → ℝ, On F x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = y := by
  let C : Set (Fin r → ℝ) := {v | ∃ x : Fin N → ℝ, On F x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = v}
  have sub : sites T W F 1 ⊆ C := by
    rintro _ ⟨p,⟨z,hz,bz,zt,zw⟩,rfl⟩
    refine ⟨realGain z,fun i hi ↦ by simp [realGain,hz i hi],?_,?_,?_⟩
    · intro i
      rcases bz i with e|e <;> simp [realGain,e]
    · rw [real_image,zt]
      ext
      simp [realGain]
    rw [real_image,zw]
  apply convexHull_min sub _ inHull
  rintro _ ⟨x,hx,bx,xt,rfl⟩ _ ⟨z,hz,bz,zt,rfl⟩ a b ha hb hab
  refine ⟨a • x + b • z,fun i hi ↦ by simp [hx i hi,hz i hi],?_,?_,?_⟩
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (bx i).1) (mul_nonneg hb (bz i).1),
      (add_le_add (mul_le_of_le_one_right ha (bx i).2)
        (mul_le_of_le_one_right hb (bz i).2)).trans_eq hab⟩
  · rw [mulVec_add,mulVec_smul,mulVec_smul,xt,zt,smul_zero,smul_zero,add_zero]
  rw [mulVec_add,mulVec_smul,mulVec_smul]

theorem wide_lift (r : ℕ) (hr : 0 < r) (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ) (F : Finset (Fin N)), Wide (sites T W F 1) K →
      ∃ (x : Fin N → ℝ) (v : Fin r → ℤ), On F x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ τ) ∧
        realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = realGain v ∧ v ≠ 0 := by
  obtain ⟨K,hK,hit⟩ := flatHits flatness r 1 zero_lt_one τ hτ
  refine ⟨K,hK,?_⟩
  intro N h T W F wide
  obtain ⟨p,z,y,residue,hy,eq⟩ := hit _ (sites_finite T W F 1) wide _ (zero_site T W F 1) 1
  obtain ⟨x,hx,bx,xt,xw⟩ := convex_lift hy
  simp only [Nat.cast_one,one_smul,smul_zero,zero_add] at eq
  refine ⟨τ • x,p,fun i hi ↦ by simp [hx i hi],fun i ↦ ?_,?_,?_,?_⟩
  · exact ⟨mul_nonneg hτ.le (bx i).1,mul_le_of_le_one_right hτ.le (bx i).2⟩
  · rw [mulVec_smul,xt,smul_zero]
  · rw [mulVec_smul,xw,eq]
  intro e
  have bad := congrFun residue ⟨0,hr⟩
  norm_num [e] at bad
  omega

end GroupOptimization.GeneralDeltaIP.Gain
