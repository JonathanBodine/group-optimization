import GeneralDeltaChallenges.WordParts

/-! # One signed correction in a class of parts

A positive error requires an unselected part, while a negative error
requires a selected part. A class with zero error needs no representative.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.WordQuota

open Finset

variable {m : ℕ}

theorem correction (U S : Finset (Fin m)) (hs : S ⊆ U)
    {θ ε e : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hε : 0 < ε)
    (err : e = θ * (U.card : ℝ) - S.card) (small : |e| ≤ ε) :
    ∃ (s : Fin m → ℤ) (b : ℝ),
      (∀ i, (i ∈ S → -1 ≤ s i ∧ s i ≤ 0) ∧ (i ∉ S → 0 ≤ s i ∧ s i ≤ 1)) ∧
      (∀ i j, s i ≠ 0 → s j ≠ 0 → i = j) ∧
      (0 ≤ b ∧ b ≤ ε) ∧ ∑ i ∈ U, b * (s i : ℝ) = e := by
  by_cases hz : e = 0
  · exact ⟨fun _ ↦ 0,0,by simp,by simp,⟨le_rfl,hε.le⟩,by simp [hz]⟩
  have rep : ∃ (j : Fin m) (d : ℤ), j ∈ U ∧
      ((j ∈ S ∧ d = -1) ∨ (j ∉ S ∧ d = 1)) ∧ |e| * (d : ℝ) = e := by
    rcases lt_or_gt_of_ne hz with hn|hp
    · have h : 0 < (S.card : ℝ) :=
        (mul_nonneg hθ.le (Nat.cast_nonneg _)).trans_lt (sub_neg.mp (err ▸ hn))
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast h)
      exact ⟨j,-1,hs hj,Or.inl ⟨hj,rfl⟩,by simp [abs_of_neg hn]⟩
    have h : (S.card : ℝ) < U.card :=
      (sub_pos.mp (err ▸ hp)).trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hθ'.le)
    obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < U.card by exact_mod_cast h)
    exact ⟨j,1,hj,Or.inr ⟨hj',rfl⟩,by simp [abs_of_pos hp]⟩
  obtain ⟨j,d,hj,sign,eq⟩ := rep
  refine ⟨fun i ↦ if i = j then d else 0,|e|,?_,?_,⟨abs_nonneg _,small⟩,?_⟩
  · intro i
    by_cases h : i = j
    · subst i
      rcases sign with ⟨hm,rfl⟩ | ⟨hm,rfl⟩ <;> simp [hm]
    simp [h]
  · intro i k hi hk
    exact (show i = j by by_contra h; simp [h] at hi).trans
      (show k = j by by_contra h; simp [h] at hk).symm
  rw [sum_eq_single_of_mem j hj]
  · simpa using eq
  exact fun i _ hi ↦ by simp [hi]

end GroupOptimization.GeneralDeltaIP.Gain.WordQuota
