import GeneralDeltaIP.BoxVertex.Step

/-! # Improving a linear objective on the original face of the cube -/

namespace GroupOptimization.GeneralDeltaIP.Gain.WordVertex

open Matrix Finset

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {x w : Fin N → ℝ}

private theorem orient (c : Fin N → ℝ) (hs : On (free x) w)
    (hk : realMatrix T *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ v : Fin N → ℝ, On (free x) v ∧ realMatrix T *ᵥ v = 0 ∧ v ≠ 0 ∧ 0 ≤ c ⬝ᵥ v := by
  by_cases hp : 0 ≤ c ⬝ᵥ w
  · exact ⟨w, hs, hk, hn, hp⟩
  refine ⟨-w, fun i hi ↦ by simp [hs i hi], by rw [mulVec_neg, hk, neg_zero],
    neg_ne_zero.mpr hn, ?_⟩
  rw [dotProduct_neg]
  exact neg_nonneg.mpr (le_of_not_ge hp)

/-- In the face where all original endpoints stay fixed, choose a point
with the fewest free coordinates among those with no loss of value. -/
theorem face (c : Fin N → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ht : realMatrix T *ᵥ x = 0) :
    ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ realMatrix T *ᵥ y = 0 ∧
      c ⬝ᵥ x ≤ c ⬝ᵥ y ∧ (∀ i, i ∉ free x → y i = x i) ∧
      ∀ w : Fin N → ℝ, On (free y) w → realMatrix T *ᵥ w = 0 → w = 0 := by
  classical
  let P (n : ℕ) := ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ realMatrix T *ᵥ y = 0 ∧
    c ⬝ᵥ x ≤ c ⬝ᵥ y ∧ (∀ i, i ∉ free x → y i = x i) ∧ (free y).card = n
  have ex : ∃ n, P n := ⟨_, x, box, ht, le_rfl, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨y, bys, hy, hc, he, hm⟩ := Nat.find_spec ex
  refine ⟨y, bys, hy, hc, he, ?_⟩
  intro w hs hk
  by_contra hn
  obtain ⟨v, hv, hvk, hvn, hp⟩ := orient c hs hk hn
  obtain ⟨t, ht', bz, hf⟩ := BoxVertex.step bys hv hvn
  apply (card_lt_card hf).not_ge
  apply hm.trans_le
  apply Nat.find_min' ex
  refine ⟨_, bz, ?_, hc.trans ?_, ?_, rfl⟩
  · rw [mulVec_add, mulVec_smul, hy, hvk, smul_zero, add_zero]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht'.le hp)
  · intro i hi
    have hiy : i ∉ free y := by simpa [he i hi] using hi
    simp [hv i hiy, he i hi]

end GroupOptimization.GeneralDeltaIP.Gain.WordVertex
