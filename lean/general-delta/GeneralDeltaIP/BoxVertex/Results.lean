import GeneralDeltaIP.BoxVertex.Step

/-! # A basic point in a box without increasing a prescribed coordinate sum -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

namespace BoxVertex

variable {J : Type} {N : ℕ} {A : Matrix J (Fin N) ℤ}
  {F : Finset (Fin N)} {x w : Fin N → ℝ}

private theorem orient (S : Finset (Fin N)) (hs : On (free x) w)
    (hk : realMatrix A *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ v : Fin N → ℝ, On (free x) v ∧ realMatrix A *ᵥ v = 0 ∧ v ≠ 0 ∧
      (∑ i ∈ S, v i) ≤ 0 := by
  by_cases h : (∑ i ∈ S, w i) ≤ 0
  · exact ⟨w, hs, hk, hn, h⟩
  refine ⟨-w, fun i hi ↦ by simp [hs i hi], by rw [mulVec_neg, hk, neg_zero],
    neg_ne_zero.mpr hn, ?_⟩
  rw [← neg_nonneg] at h
  simp only [Pi.neg_apply, sum_neg_distrib]
  exact le_of_not_ge h

theorem improve (S : Finset (Fin N)) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : On (free x) w) (hk : realMatrix A *ᵥ w = 0) (hn : w ≠ 0) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      realMatrix A *ᵥ y = realMatrix A *ᵥ x ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
      (free y).card < (free x).card := by
  obtain ⟨v, hv, hvk, hvn, hvS⟩ := orient S hs hk hn
  obtain ⟨t, ht, hy, hf⟩ := step box hv hvn
  refine ⟨x + t • v, ?_, hy, ?_, ?_, card_lt_card hf⟩
  · intro i hi
    have h : i ∉ free x := by simp [hx i hi]
    simp [hx i hi, hv i h]
  · rw [mulVec_add, mulVec_smul, hvk, smul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hvS)

end BoxVertex

/-- Minimize the number of free coordinates over the feasible points
whose sum on S is no larger than the original sum. Any dependence on
the remaining free columns would give a further improvement. -/
theorem vertex {J : Type} [Fintype J] {N : ℕ} (A : Matrix J (Fin N) ℤ)
    (F S : Finset (Fin N)) (x : Fin N → ℝ) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      realMatrix A *ᵥ y = realMatrix A *ᵥ x ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
      ∀ w : Fin N → ℝ, On (free y) w → realMatrix A *ᵥ w = 0 → w = 0 := by
  classical
  let P (n : ℕ) := ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
    realMatrix A *ᵥ y = realMatrix A *ᵥ x ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
    (free y).card = n
  have ex : ∃ n, P n := ⟨_, x, hx, box, rfl, le_rfl, rfl⟩
  obtain ⟨y, hy, hybox, he, hl, hm⟩ := Nat.find_spec ex
  refine ⟨y, hy, hybox, he, hl, ?_⟩
  intro w hs hk
  by_contra hn
  obtain ⟨z, hz, bz, hze, hzl, hlt⟩ := BoxVertex.improve S hy hybox hs hk hn
  exact hlt.not_ge (hm.trans_le (Nat.find_min' ex
    (show P (free z).card from ⟨z, hz, bz, hze.trans he, hzl.trans hl, rfl⟩)))

end GroupOptimization.GeneralDeltaIP.Gain
