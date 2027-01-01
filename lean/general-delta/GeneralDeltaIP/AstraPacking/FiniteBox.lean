import GeneralDeltaChallenges.Paper7Flatness
import GeneralDeltaIP.AstraPacking.VertexPrice

/-! # A finite rational set witnessing the width -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Marks
variable {p d : ℕ} {w : ℝ} {a : Fin r → ℤ} {c z q : Fin N → ℤ}

theorem witnesses (u : MaxMinors T d) (W : Matrix (Fin r) (Fin N) ℤ)
    (wide : Wide (continuousGains T W) w) :
    ∃ S : Set (Fin r → ℝ), S.Finite ∧ (0 : Fin r → ℝ) ∈ S ∧ RationalPoints S ∧ Wide S w ∧
      convexHull ℝ S ⊆ continuousGains T W := by
  let y (z : Fin N → ℤ) := (d.factorial : ℝ)⁻¹ • realGain z
  let B := {z : Fin N → ℤ | (∀ i, 0 ≤ z i ∧ z i ≤ d.factorial) ∧ realMatrix T *ᵥ y z = 0}
  have fin : B.Finite :=
    (Set.Finite.pi (fun _ : Fin N ↦ Set.finite_Icc (0 : ℤ) (d.factorial : ℤ))).subset
      (fun _ h i _ ↦ h.1 i)
  let S := (fun z ↦ realMatrix W *ᵥ y z) '' B
  have hn := Nat.factorial_pos d
  have best (c : Fin r → ℝ) {v : Fin r → ℝ} (h : v ∈ continuousGains T W) :
      ∃ x ∈ S, c ⬝ᵥ x ≤ c ⬝ᵥ v := by
    obtain ⟨x,b,k,rfl⟩ := h
    obtain ⟨z,a,t,e⟩ := points u x (c ᵥ* realMatrix W) b k
    exact ⟨_,⟨z,⟨a,t⟩,rfl⟩,by rw [dotProduct_mulVec,dotProduct_mulVec];exact e⟩
  refine ⟨S,fin.image _,⟨0,?_,?_⟩,?_,?_,?_⟩
  · simp [B,y,show realGain (0 : Fin N → ℤ) = 0 by ext;simp [realGain]]
  · simp [y,show realGain (0 : Fin N → ℤ) = 0 by ext;simp [realGain]]
  · rintro _ ⟨z,_,rfl⟩ i
    exact ⟨∑ j, (W i j : ℚ) * ((d.factorial : ℚ)⁻¹ * z j),
      by simp [y,realGain,realMatrix,mulVec,dotProduct]⟩
  · intro a ha
    obtain ⟨v,hv,z,hz,h⟩ := wide a ha
    obtain ⟨x,b,l⟩ := best (-realGain a) hv
    obtain ⟨u,f,t⟩ := best (realGain a) hz
    rw [neg_dotProduct,neg_dotProduct] at l
    rw [dotProduct_sub] at h
    exact ⟨x,b,u,f,by rw [dotProduct_sub];linarith⟩
  apply convexHull_min
  · rintro _ ⟨z,⟨a,t⟩,rfl⟩
    refine ⟨y z,fun i ↦ ?_,t,rfl⟩
    change 0 ≤ (d.factorial : ℝ)⁻¹ * z i ∧ (d.factorial : ℝ)⁻¹ * z i ≤ 1
    exact ⟨mul_nonneg (by positivity) (by exact_mod_cast (a i).1),
      (inv_mul_le_iff₀ (by positivity : (0:ℝ) < d.factorial)).mpr
        (by rw [mul_one];exact_mod_cast (a i).2)⟩
  rintro _ ⟨x,bx,xt,rfl⟩ _ ⟨z,bz,zt,rfl⟩ a b ha hb hab
  refine ⟨a • x + b • z,?_,?_,?_⟩
  · intro i
    exact ⟨add_nonneg (mul_nonneg ha (bx i).1) (mul_nonneg hb (bz i).1),
      (add_le_add (mul_le_of_le_one_right ha (bx i).2)
        (mul_le_of_le_one_right hb (bz i).2)).trans_eq hab⟩
  · rw [mulVec_add,mulVec_smul,mulVec_smul,xt,zt,smul_zero,smul_zero,add_zero]
  rw [mulVec_add,mulVec_smul,mulVec_smul]

end Marks
end GroupOptimization.GeneralDeltaIP.AstraPacking