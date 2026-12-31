import GeneralDeltaChallenges.KeepGain
import GeneralDeltaIP.GainSeparation.Results

/-! # A separated gain detects the change in a perturbed lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

theorem forceOne (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    {F S A : Finset (Fin N)} {δ H : ℝ} (pos : 0 < δ) (small : δ ≤ 1/2)
    (large : 1 ≤ H) (fix : Modify T F S A δ H)
    {z : Fin N → ℝ} (onF : On F z) (box : ∀ i ∈ F, 2*δ ≤ z i ∧ z i ≤ 1/2)
    (ker : realMatrix T *ᵥ z = 0)
    (fail : ¬∃ y, On S y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = realMatrix W *ᵥ z) :
    ∃ (f : (Fin r → ℝ) →ₗ[ℝ] ℝ) (e : Fin N → ℝ),
      (On F e ∧ On A e ∧ realMatrix T *ᵥ e = 0 ∧ ∀ i, |e i| ≤ H) ∧
      (∀ x, On F x → realMatrix T *ᵥ x = 0 → (∀ i, |x i| ≤ 1) →
        f (realMatrix W *ᵥ x) ≤ 1) ∧ δ < f (realMatrix W *ᵥ e) := by
  have norm (i) : |z i| ≤ 1 := by
    by_cases hi : i ∈ F
    · rw [abs_le]
      constructor <;> linarith [(box i hi).1,(box i hi).2]
    simp [onF i hi]
  obtain ⟨f,v,⟨sv,kv,bv⟩,gain,bound,sep⟩ :=
    gainSeparation T W F S H (by linarith) z onF ker norm fail
  let w := z + δ • v
  have sw : On F w := fun i hi ↦ by simp [w,onF i hi,sv i hi]
  have kw : realMatrix T *ᵥ w = 0 := by
    unfold w
    rw [mulVec_add,mulVec_smul,ker,kv,smul_zero,add_zero]
  have bw : Interior F δ w := by
    refine ⟨sw,fun i hi ↦ ?_⟩
    obtain ⟨lo,up⟩ := box i hi
    obtain ⟨bot,top⟩ := abs_le.mp (bv i)
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> nlinarith
  obtain ⟨y,sy,by',ky,same⟩ := fix.2 w bw kw
  refine ⟨f,w-y,⟨?_,?_,?_,?_⟩,bound,?_⟩
  · intro i hi
    simp [sw i hi,sy i (fun h ↦ hi (fix.1 h))]
  · intro i hi
    simp [same i hi]
  · rw [mulVec_sub,kw,ky,sub_zero]
  · intro i
    have range : 0 ≤ w i ∧ w i ≤ 1 := by
      by_cases hi : i ∈ F
      · exact ⟨pos.le.trans (bw.2 i hi).1,(bw.2 i hi).2⟩
      simp [sw i hi]
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith [(by' i).1,(by' i).2,range.1,range.2]
  have strict := sep y sy by' ky
  unfold w
  rw [mulVec_sub,mulVec_add,mulVec_smul,map_sub,map_add,map_smul,gain,smul_eq_mul]
  linarith

end GroupOptimization.GeneralDeltaIP.Terrain
