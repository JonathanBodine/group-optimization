import GeneralDeltaChallenges.ExactPricing
import GeneralDeltaIP.Pricing.WeightsMath
import GeneralDeltaIP.Threshold.Basic

/-! # A short objective for every pinning of a binary fiber -/

namespace GroupOptimization.GeneralDeltaIP.Gain.FiberCost

open Matrix GroupSFM GroupSFM.Machine Pricing TrimodularIP.PriceReduction

variable {n : ℕ} {I : Box n} {x y : Fin n → ℤ}

/-- The compression cutoff is strict. Two words in the box differ by
at most one per coordinate, so the cutoff n + 1 covers every pair. -/
theorem compare (c : Fin n → ℤ) (hx : I.Contains x) (hy : I.Contains y) :
    weights c ⬝ᵥ x ≤ weights c ⬝ᵥ y ↔ c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  have h : (∑ j, |(y - x) j|) < ((n + 1 : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _j : Fin n, (1 : ℤ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have := hx.binary j
        have := hy.binary j
        rw [Pi.sub_apply, abs_le]
        omega
      _ < _ := by simp
  have he := (weights_spec c).2 (y - x) h
  rwa [dotProduct_sub, dotProduct_sub, sub_nonneg, sub_nonneg] at he

theorem correct (J : Task) (B : Box J.n) (c : Fin J.n → ℤ) (out : Value)
    (h : J.optimal B (weights c) out) : J.optimal B c out := by
  rcases h with h | ⟨z, hz, hf, hm⟩
  · exact .inl h
  exact .inr ⟨z, hz, hf, fun w hw ↦ (compare c hf.1 hw.1).mp (hm w hw)⟩

/-- Convert a per-coordinate bit bound to a bound on the diameter
used by the value search. This includes the empty cost vector. -/
theorem diameter (c : Fin n → ℤ) {b : ℕ} (h : ∀ j, (c j).natAbs.size ≤ b) :
    (2 * (norm c).natAbs).size ≤ 2 * n + b := by
  have hn : (norm c).natAbs ≤ n * 2 ^ b := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_nonneg (norm_nonneg c)]
    calc
      norm c ≤ ∑ _j : Fin n, ((2 ^ b : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Int.natCast_natAbs, Int.ofNat_le]
        exact (Nat.size_le.mp (h j)).le
      _ = _ := by simp
  apply Nat.size_le.mpr
  rw [pow_add]
  refine (Nat.mul_le_mul_left 2 hn).trans_lt ?_
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

/-- One degree works simultaneously for every task, box and price vector. -/
theorem degree : ∃ k : ℕ, ∀ (n : ℕ) (c : Fin n → ℤ),
    (2 * (norm (weights c)).natAbs).size ≤ (n + 2)^k := by
  have hn : Time (fun n : ℕ ↦ n) (fun n ↦ n) := Small.base
  obtain ⟨k, hk⟩ := Time.bound (((Small.const 2).mul hn).add (radixTime hn (hn.add (.const 1))))
  exact ⟨k, fun n c ↦ (diameter (weights c) (weights_spec c).1).trans (hk n)⟩

end GroupOptimization.GeneralDeltaIP.Gain.FiberCost
