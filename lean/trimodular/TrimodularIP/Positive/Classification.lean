import TrimodularIP.Positive.Triple

/-! # The three possible upper bounds from the origin value of a certificate -/
noncomputable section
namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {v : Fin n → ℝ} {j : κ} {S : Set ι} {b : ι ⊕ κ → ℤ}

namespace Certificate

theorem empty_sum [Fintype τ] {a : τ → ℤ} (ha : 0 ≤ a) (hs : ∑ i, a i = 0)
    (y : τ → ℝ) : realVec a ⬝ᵥ y = 0 := by
  have he (i : τ) : a i = 0 := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ ha i)).mp hs i (mem_univ i)
  simp [dotProduct,he]

theorem single_sum [Fintype τ] {a : τ → ℤ} (ha : 0 ≤ a) (hs : ∑ i, a i = 1) :
    ∃ i, ∀ y : τ → ℝ, realVec a ⬝ᵥ y = y i := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have h0 : 0 ≤ a i := ha i
  have h1 := sum_erase_add _ a (mem_univ i)
  rw [hs] at h1
  have hn : 0 ≤ ∑ k ∈ univ.erase i, a k := sum_nonneg fun k _ ↦ ha k
  have he : ∑ k ∈ univ.erase i, a k = 0 := by omega
  refine ⟨i,fun y ↦ ?_⟩
  rw [dotProduct,sum_eq_single i,realVec_apply,show a i = 1 by omega]
  · simp
  · intro k hk hki
    have hz := (sum_eq_zero_iff_of_nonneg (fun t _ ↦ ha t)).mp he k (mem_erase.mpr ⟨hki,hk⟩)
    simp [hz]
  simp

variable [Fintype ι] [Fintype κ]

/-- Old upper positions cost three thirds, loose upper rows two and loose
lower rows one. Old lower positions contribute only a nonnegative remainder. -/
theorem split_bounds (h : Certificate D F j v S b) :
    ∃ (a : ι → ℤ) (u l : κ → ℤ), 0 ≤ a ∧ 0 ≤ u ∧ 0 ≤ l ∧
      3 * (∑ i, a i) + 2 * (∑ i, u i) + (∑ i, l i) = 3 ∧
      ∀ y, On D S y → 0 ≤ realMat D *ᵥ y →
        gain F j y ≤ realVec a ⬝ᵥ (realMat D *ᵥ y) +
          realVec u ⬝ᵥ (F *ᵥ y) - realVec l ⬝ᵥ (F *ᵥ y) := by
  let a := fun i ↦ if (realMat D *ᵥ v) i = 1 then b (.inl i) else 0
  let u := fun i ↦ if read D F v (.inr i) = 1 then b (.inr i) else 0
  let l := lower D F v b
  refine ⟨a,u,l,?_,?_,?_,?_,?_⟩
  · intro i
    change 0 ≤ a i
    unfold a
    split
    · exact h.nonneg _
    exact le_rfl
  · intro i
    change 0 ≤ u i
    unfold u
    split
    · exact h.nonneg _
    exact le_rfl
  · intro i
    change 0 ≤ l i
    unfold l lower
    split
    · exact h.nonneg _
    exact le_rfl
  · have ho := h.origin
    rw [dotProduct,Fintype.sum_sum_type] at ho
    have ha (i : ι) : realVec b (.inl i) * T D F v (-v) (.inl i) = (a i : ℝ) := by
      rw [T_eval,read_old,mulVec_neg,Pi.neg_apply]
      change (b (.inl i) : ℝ) * (inward _ * -(realMat D *ᵥ v) i) = _
      unfold a inward
      by_cases e : (realMat D *ᵥ v) i = 0
      · simp [e]
      by_cases f : (realMat D *ᵥ v) i = 1
      · simp [f]
      simp [e,f]
    have hu (i : κ) : realVec b (.inr i) * T D F v (-v) (.inr i) =
        (2 * (u i : ℝ) + (l i : ℝ)) / 3 := by
      rw [T_eval,mulVec_neg,Pi.neg_apply]
      change (b (.inr i) : ℝ) * (inward _ * -(F *ᵥ v) i) = _
      unfold inward u l lower
      by_cases e : read D F v (.inr i) = 0
      · rw [e,show (F *ᵥ v) i = -1/3 by rw [read_loose] at e; linarith]
        norm_num
        ring
      rw [ite_eq_right e,ite_eq_right e]
      split
      · next e' => rw [show (F *ᵥ v) i = 2/3 by rw [read_loose] at e'; linarith]; push_cast; ring
      simp
    simp only [ha,hu,← sum_div,sum_add_distrib,← mul_sum] at ho
    suffices (3:ℝ) * (∑ i, (a i : ℝ)) + 2 * (∑ i, (u i : ℝ)) + (∑ i, (l i : ℝ)) = 3 by
      exact_mod_cast this
    linarith
  intro y hy hn
  have he := h.eval y hy
  rw [dotProduct,Fintype.sum_sum_type] at he
  have ha : -(realVec a ⬝ᵥ (realMat D *ᵥ y)) ≤
      ∑ i, realVec b (.inl i) * T D F v y (.inl i) := by
    rw [dotProduct,← sum_neg_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [T_eval,read_old]
    change -((a i : ℝ) * _) ≤ (b (.inl i) : ℝ) * (inward _ * (realMat D *ᵥ y) i)
    have hb : (0:ℝ) ≤ b (.inl i) := by exact_mod_cast (show 0 ≤ b (.inl i) from h.nonneg _)
    unfold a inward
    split_ifs <;> push_cast <;> nlinarith [mul_nonneg hb (hn i)]
  have hu : ∑ i, realVec b (.inr i) * T D F v y (.inr i) =
      realVec l ⬝ᵥ (F *ᵥ y) - realVec u ⬝ᵥ (F *ᵥ y) := by
    rw [dotProduct,dotProduct,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [T_eval]
    change (b (.inr i) : ℝ) * (inward _ * (F *ᵥ y) i) = (l i : ℝ) * _ - (u i : ℝ) * _
    unfold l lower u inward
    by_cases e : read D F v (.inr i) = 0
    · simp [e]
    simp only [ite_eq_right e]
    split <;> simp
  rw [hu] at he
  linarith

theorem classify (h : Certificate D F j v S b) :
    (∃ i : ι, ∀ y, On D S y → 0 ≤ realMat D *ᵥ y → gain F j y ≤ (realMat D *ᵥ y) i) ∨
    (∃ p q : κ, ∀ y, On D S y → 0 ≤ realMat D *ᵥ y →
      gain F j y ≤ (F *ᵥ y) q - (F *ᵥ y) p) ∨
    ∃ m, Triple D F j S m := by
  obtain ⟨a,u,l,ha,hu,hl,he,hd⟩ := h.split_bounds
  have hA : 0 ≤ ∑ i, a i := sum_nonneg fun i _ ↦ ha i
  have hU : 0 ≤ ∑ i, u i := sum_nonneg fun i _ ↦ hu i
  have hL : 0 ≤ ∑ i, l i := sum_nonneg fun i _ ↦ hl i
  by_cases h0 : ∑ i, a i = 0
  · right
    by_cases h1 : ∑ i, u i = 0
    · right
      refine ⟨l,hl,by omega,fun y hy hn ↦ ?_⟩
      simpa only [empty_sum ha h0,empty_sum hu h1,add_zero,zero_sub,phi] using hd y hy hn
    obtain ⟨p,hp⟩ := single_sum hl (by omega)
    obtain ⟨q,hq⟩ := single_sum hu (by omega)
    left
    refine ⟨p,q,fun y hy hn ↦ ?_⟩
    simpa only [empty_sum ha h0,hp,hq,zero_add] using hd y hy hn
  obtain ⟨i,hi⟩ := single_sum ha (by omega)
  left
  refine ⟨i,fun y hy hn ↦ ?_⟩
  simpa only [hi,empty_sum hu (by omega),empty_sum hl (by omega),add_zero,sub_zero] using hd y hy hn

end Certificate
end GroupOptimization.TrimodularIP.Positive
