import GeneralDeltaChallenges.Batching
import GeneralDeltaIP.Halving.Label

/-! # A conformal half-step from scalar batching

The first paragraph of the proof of 72704d8a4393e060. Pairing with the
Bézout vector transfers divisibility from the gain to the total weight.
The signs in the splitting hypothesis bound every subsum coordinatewise.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N r k : ℕ}

private theorem primitive_dvd {n m : ℕ} {p q z : Fin r → ℤ}
    (hqp : q ⬝ᵥ p = 1) (heq : (n : ℤ) • p = (2 * (m : ℤ)) • z) :
    2 * m ∣ n := by
  have h := congrArg (fun x => q ⬝ᵥ x) heq
  simp only [dotProduct_smul, hqp, smul_eq_mul, mul_one] at h
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨q ⬝ᵥ z, h⟩

private theorem half_gain {x y : Fin r → ℤ} {m : ℕ}
    (heq : (2 : ℤ) • x = (2 * (m : ℤ)) • y) : x = (m : ℤ) • y := by
  rw [mul_smul, two_smul, two_smul] at heq
  funext j
  have h := congrFun heq j
  simp only [Pi.add_apply] at h
  omega

private theorem conformal_sum {v : Fin k → Fin N → ℤ} {u : Fin N → ℤ}
    (hsum : ∑ i, v i = u)
    (hsign : ∀ i j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0))
    (s : Finset (Fin k)) (j : Fin N) :
    min 0 (u j) ≤ (∑ i ∈ s, v i) j ∧ (∑ i ∈ s, v i) j ≤ max 0 (u j) := by
  have hall : ∑ i, v i j = u j := by
    simpa only [Finset.sum_apply] using congrFun hsum j
  rw [Finset.sum_apply]
  rcases le_total 0 (u j) with h | h
  · rw [min_eq_left h, max_eq_right h]
    refine ⟨sum_nonneg fun i _ => (hsign i j).1 h, ?_⟩
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun i _ _ => (hsign i j).1 h).trans_eq hall
  · rw [min_eq_right h, max_eq_left h]
    refine ⟨?_, sum_nonpos fun i _ => (hsign i j).2 h⟩
    exact hall.ge.trans (sum_le_sum_of_subset_of_nonpos (subset_univ s)
      fun i _ _ => (hsign i j).2 h)

theorem halving_of_batching (hb : Batching) : Halving := by
  intro N h r G _ _ T W γ B m hB split K hdiv hm u z hT hγ hW
  by_cases hz : W *ᵥ u = 0
  · refine ⟨0, mulVec_zero T, label_zero γ, ?_, fun j => ⟨min_le_left _ _, le_max_left _ _⟩⟩
    rw [mulVec_zero]
    apply half_gain
    rw [smul_zero, ← hW, hz]
  obtain ⟨p, q, k, v, w, hqp, hsum, hv⟩ := split u hT hz
  have gain (s : Finset (Fin k)) :
      W *ᵥ (∑ i ∈ s, v i) = ((∑ i ∈ s, w i : ℕ) : ℤ) • p := by
    rw [mulVec_sum, Nat.cast_sum, sum_smul]
    exact sum_congr rfl fun i _ => (hv i).2.1
  have ht := (gain univ).symm
  rw [hsum, hW] at ht
  have hlabels : ∑ i, label γ (v i) = 0 := by rw [← label_sum, hsum, hγ]
  obtain ⟨s, _, hzero, hhalf⟩ := hb univ (fun i => label γ (v i)) w B m hB
    (fun i _ => (hv i).2.2.1) hlabels hdiv hm (primitive_dvd hqp ht)
  refine ⟨∑ i ∈ s, v i, ?_, ?_, ?_, conformal_sum hsum (fun i => (hv i).2.2.2) s⟩
  · rw [mulVec_sum]
    exact sum_eq_zero fun i _ => (hv i).1
  · rw [label_sum, hzero]
  · rw [gain]
    apply half_gain
    rw [← mul_smul, ← ht, ← hhalf, Nat.cast_mul, Nat.cast_ofNat]

end GroupOptimization.GeneralDeltaIP.Gain
