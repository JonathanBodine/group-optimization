import GeneralDeltaIP.StableLP.Slack
import GeneralDeltaIP.EdgeMass.Results

/-! # Endpoint prices for a fractional stable set -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

variable {Z : Solution V}

/-- In a dual evaluation the two orientations are charged to both endpoints.
This includes both contributions when the endpoints coincide. -/
private theorem evaluation (h : (model G A w).Cert Z) (x : V → ℚ) :
    profit w x = (∑ i, multiplier Z (.inl i) * (-x i)) +
      ((∑ i, multiplier Z (.inr (.inl i)) * x i) +
       ∑ i, mass (prices G A Z) i * x i) := by
  rw [← dual_evaluation h, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, chargeSum (prices G A Z) x]
  simp only [lower_row, upper_row, edge_row]
  congr 2
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases act : active G A i j <;> simp [prices, act, multiplier]

theorem balance (h : (model G A w).Cert Z) (i : V) :
    (w i : ℚ) = -multiplier Z (.inl i) +
      (multiplier Z (.inr (.inl i)) + mass (prices G A Z) i) := by
  simpa [profit, mul_ite] using evaluation h (fun j ↦ if j = i then 1 else 0)

theorem certified : Certified := by
  intro V _ G A w Z h
  refine ⟨optimal_point h, prices_loads h, prices_tight h, ?_, ?_, ?_⟩
  · intro i pos lt
    have mem : i ∈ A := by
      by_contra bad
      exact pos.ne' ((feasible_point h).outside i bad)
    rw [balance h i, lower_zero h i pos, upper_zero h i mem lt]
    simp
  · intro i one
    rw [balance h i, lower_zero h i (by rw [one]; exact zero_lt_one)]
    simpa using multiplier_nonneg h (.inr (.inl i))
  · intro i mem zero
    rw [balance h i, upper_zero h i mem (by rw [zero]; exact zero_lt_one)]
    simpa using multiplier_nonneg h (.inl i)

end GroupOptimization.GeneralDeltaIP.Stable.Relax
