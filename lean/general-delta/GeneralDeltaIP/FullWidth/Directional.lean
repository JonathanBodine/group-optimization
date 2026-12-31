import GeneralDeltaChallenges.Residual
import GeneralDeltaIP.WordVertex.Results
import GeneralDeltaIP.ThinLift.Transfer

/-!
# Testing a gain direction using two words

Perturb a point with interior margin δ by δ times an arbitrary signed
kernel vector in the unit box. TU optimization gives a word above
the perturbed price and a word below the original price.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem word_above (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (W : Matrix (Fin r) (Fin N) ℤ) (a : Fin r → ℝ) (x : Fin N → ℝ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : realMatrix T *ᵥ x = 0) :
    ∃ u ∈ sites T W univ 1, a ⬝ᵥ (realMatrix W *ᵥ x) ≤ a ⬝ᵥ u := by
  obtain ⟨y,hy,yt,price,_⟩ := tu_word tu full x (a ᵥ* realMatrix W) box ht
  rw [← dotProduct_mulVec,← dotProduct_mulVec,real_image] at price
  refine ⟨_,⟨W *ᵥ y,⟨y,fun i hi ↦ False.elim (hi (mem_univ i)),hy,yt,by simp⟩,?_⟩,price⟩
  simp

theorem width_price (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    {y : Fin N → ℝ} (hy : InFace T univ d y) (a : Fin r → ℤ)
    (x : Fin N → ℝ) (box : ∀ i, |x i| ≤ 1) (ht : realMatrix T *ᵥ x = 0) :
    ∃ u ∈ sites T W univ 1, ∃ v ∈ sites T W univ 1,
      (1 / (2 * (d.factorial : ℝ))) * (realGain (a ᵥ* W) ⬝ᵥ x) ≤ realGain a ⬝ᵥ (u - v) := by
  let δ := 1 / (2 * (d.factorial : ℝ))
  have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have pos : 0 < δ := by unfold δ; positivity
  have half : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have margin (i : Fin N) : δ ≤ y i ∧ y i ≤ 1/2 := hy.2.1 i (mem_univ i)
  have first (i) : 0 ≤ y i ∧ y i ≤ 1 :=
    ⟨pos.le.trans (margin i).1,(margin i).2.trans (by norm_num)⟩
  have second (i) : 0 ≤ (y + δ • x) i ∧ (y + δ • x) i ≤ 1 := by
    obtain ⟨lo,hi⟩ := margin i
    have b := mul_le_mul_of_nonneg_left (box i) pos.le
    rw [← abs_of_pos pos,← abs_mul,abs_le] at b
    rw [abs_of_pos pos] at b
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith
  obtain ⟨v,hv,bot⟩ := word_above tu full W (-realGain a) y first hy.2.2
  obtain ⟨u,hu,top⟩ := word_above tu full W (realGain a) _ second
    (by rw [mulVec_add,mulVec_smul,hy.2.2,ht,smul_zero,add_zero])
  rw [neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at bot
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul] at top
  have cast : realGain (a ᵥ* W) = realGain a ᵥ* realMatrix W :=
    funext fun i ↦ (Int.castRingHom ℝ).map_vecMul W a i
  refine ⟨u,hu,v,hv,?_⟩
  rw [cast,← dotProduct_mulVec,dotProduct_sub]
  change δ * _ ≤ _
  linarith

end GroupOptimization.GeneralDeltaIP.Gain
