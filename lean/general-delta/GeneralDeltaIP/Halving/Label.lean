import GeneralDeltaChallenges.Halving

/-! # Additivity of the signed label -/

namespace GroupOptimization.GeneralDeltaIP.Gain

variable {N : ℕ} {G : Type} [AddCommGroup G] (γ : Fin N → G)

@[simp] theorem label_zero : label γ 0 = 0 := by
  simp [label]

theorem label_add (x y : Fin N → ℤ) : label γ (x + y) = label γ x + label γ y := by
  simp only [label, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem label_sub (x y : Fin N → ℤ) : label γ (x - y) = label γ x - label γ y := by
  simp only [label, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem label_smul (a : ℤ) (x : Fin N → ℤ) : label γ (a • x) = a • label γ x := by
  simp only [label, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem label_sum {ι : Type} (s : Finset ι) (v : ι → Fin N → ℤ) :
    label γ (∑ i ∈ s, v i) = ∑ i ∈ s, label γ (v i) := by
  simp only [label, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

end GroupOptimization.GeneralDeltaIP.Gain
