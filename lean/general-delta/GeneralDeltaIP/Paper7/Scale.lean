import GeneralDeltaIP.Paper7.Vertex
import GeneralDeltaIP.Paper7.Gain
import GeneralDeltaIP.FlexScheme.Results

/-! # Quantitative recursion on the number of pinning steps

Start with a multiple of b^q, so each exceptional step can divide the
multiplier by b exactly. At a long-cycle step half of the current vertex
lies at the required distance from both boundaries.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

open Gain Terrain Matrix Finset
open scoped Classical
open private query rescaled from GeneralDeltaIP.FlexScheme.Results

variable {N h k n r t d a c q base m : ℕ} {H ε δ : ℝ}
    {U : Matrix (Fin k) (Fin n) ℤ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {e : Fin n → Fin N}

private theorem pin_cost (hd : 0 < d) (big : d*c < base) (S : Finset (Fin N)) (size : S.card ≤ c)
    (x : Fin N → ℝ) (box : Load x 1) :
    ∑ i ∈ S, ((base : ℝ)⁻¹ • x) i < 1/(d : ℝ) := by
  have hb : 0 < (base : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' : 0 < (d : ℝ) := by positivity
  have small : (S.card : ℝ)*(d : ℝ) < base := by
    exact_mod_cast (Nat.mul_le_mul_right d size).trans_lt (by rwa [Nat.mul_comm])
  refine lt_of_le_of_lt (sum_le_sum (s := S) (g := fun _ ↦ (base : ℝ)⁻¹) fun i _ ↦
    mul_le_of_le_one_right (inv_nonneg.mpr hb.le) (box i).2) ?_
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_lt_div_iff₀ hb hd',one_mul]
  exact small

theorem solve (hd : 0 < d) (big : d*c < base) (hm : 0 < m) (hε : 0 ≤ ε)
    (budget : H ≤ ε*((m : ℝ)/2)) (large : 1 ≤ H)
    (pos : 0 < δ) (small : δ ≤ 1/2) (margin : 2*δ ≤ (1/(d : ℝ))/2)
    (enough : (r : ℝ)*(1+(a : ℝ)*H) < (t : ℝ)*δ)
    (comp : Component T U e) (bound : MaxMinors (fromRows T W) d)
    (p : Fin r → ℤ) {J : Finset (Fin n)} (scheme : Scheme U t a c δ H q J)
    {x : Fin N → ℝ} (old : On J (x ∘ e)) (box : Load x 1) (ker : realMatrix T *ᵥ x = 0)
    (gain : realMatrix W *ᵥ x = ((m*base^q : ℕ) : ℝ) • realGain p)
    (gap : ∀ i, x i ≠ 0 → 1/(d : ℝ) ≤ x i) :
    ∃ y, Leveled T W p ε y ∧ Within y x ∧ Roundable U (y ∘ e) := by
  have hb : 0 < base := by omega
  have hb' : 0 < (base : ℝ) := by positivity
  induction q using Nat.strong_induction_on generalizing J x with
  | ind j ih =>
    let F := univ.filter fun v ↦ x v ≠ 0
    have supp : On F x := fun v hv ↦ by simpa [F] using hv
    have allowed : positions e F ⊆ J := by
      intro i hi
      by_contra miss
      exact (mem_filter.mp (mem_filter.mp hi).2).2 (old i miss)
    rcases query scheme allowed with options | ⟨l,Z,eq,size,next⟩
    · obtain ⟨S,A,overlap,mods,round⟩ := globalOptions T U e F _ _ comp pos large options
      let z := (1/2 : ℝ) • x
      have inside (v) (hv : v ∈ F) : 2*δ ≤ z v ∧ z v ≤ 1/2 := by
        change 2*δ ≤ 1/2*x v ∧ 1/2*x v ≤ 1/2
        have low := gap v (mem_filter.mp hv).2
        constructor <;> linarith [(box v).2]
      have onF : On F z := fun i hi ↦ by simp [z,supp i hi]
      have zero : realMatrix T *ᵥ z = 0 := by simp [z,mulVec_smul,ker]
      obtain ⟨i,y,onS,load,yt,yw⟩ := retain pos small large enough T W F S A
        overlap mods z onF inside zero
      let M := ((m*base^j : ℕ) : ℝ)/2
      have positive : 0 < M := by unfold M; positivity
      have cost : H ≤ ε*M := by
        apply budget.trans
        apply mul_le_mul_of_nonneg_left _ hε
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
          (Nat.le_mul_of_pos_right _ (pow_pos hb j))) (by norm_num)
      have value : realMatrix W *ᵥ y = M • realGain p := by
        rw [yw]
        unfold z M
        rw [mulVec_smul,gain,smul_smul,one_div,inv_mul_eq_div]
      refine ⟨_,rescaled positive cost load yt value,?_,round i _ ?_⟩
      · intro v hv
        have off : v ∉ F := fun mem ↦ (mem_filter.mp mem).2 hv
        simp [onS v (fun mem ↦ off ((mods i).1 mem))]
      intro v hv
      simp [onS v hv]
    let z := (base : ℝ)⁻¹ • x
    have onF : On F z := fun i hi ↦ by simp [z,supp i hi]
    have unit : Load z 1 := by
      intro v
      rw [show z v = (base : ℝ)⁻¹*x v from rfl,inv_mul_eq_div]
      refine ⟨div_nonneg (box v).1 hb'.le,(div_le_iff₀ hb').mpr ?_⟩
      rw [one_mul]
      exact (box v).2.trans (by exact_mod_cast hb)
    have zero : realMatrix T *ᵥ z = 0 := by simp [z,mulVec_smul,ker]
    have value : realMatrix W *ᵥ z = ((m*base^l : ℕ) : ℝ) • realGain p := by
      unfold z
      rw [mulVec_smul,gain,eq,pow_succ,← mul_assoc,Nat.cast_mul,mul_comm _ (base : ℝ),
        mul_smul,inv_smul_smul₀ hb'.ne']
    obtain ⟨y,hy,low,yt,yw,margin'⟩ := move hd bound F (Z.image e) z p onF unit zero value
      (pin_cost hd big _ (card_image_le.trans size) x box)
    have localY : On (positions e F \ Z) (y ∘ e) := by
      intro i hi
      apply hy
      intro mem
      obtain ⟨live,free⟩ := mem_sdiff.mp mem
      exact hi (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,live⟩,
        fun hit ↦ free (mem_image_of_mem e hit)⟩)
    obtain ⟨w,final,within,round⟩ := ih l (by omega) next localY low yt yw margin'
    refine ⟨w,final,fun v hv ↦ within v (hy v ?_),round⟩
    exact fun mem ↦ (mem_filter.mp (mem_sdiff.mp mem).1).2 hv

end GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet
