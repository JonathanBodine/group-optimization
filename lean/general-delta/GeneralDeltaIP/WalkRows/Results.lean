import GeneralDeltaChallenges.WalkLP

/-! # Evaluating the root and step rows

The formulas work both for rational feasibility and for integer
certificates. When an arc returns to the same physical site, its
two endpoint terms still contribute separately.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}
    {K : Type} [CommRing K] (k : ℤ →+* K) (X : Col V → K)

private theorem unit_sum {T : Type} [Fintype T] (u : T) (Y : T → K) :
    (∑ t, k (unit u t) * Y t) = Y u := by
  simp [unit, apply_ite]

theorem root_row (z : V) :
    ((model G A w).A.map k *ᵥ X) (.inl z) =
      X (.inr (z,(z,true))) - X (.inr (z,(z,false))) := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [model, map_apply, of_apply, entries, map_zero, zero_mul, sum_const_zero,
    zero_add, map_sub, sub_mul, sum_sub_distrib, unit_sum]

theorem step_row (z : V) (u v : Node V) :
    ((model G A w).A.map k *ᵥ X) (.inr (z,u,v)) =
      if arc G A u v then X (.inr (z,u)) - X (.inr (z,v)) -
        (X (.inl u.1) + X (.inl v.1)) else 0 := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  by_cases edge : arc G A u v
  · simp only [model, map_apply, of_apply, entries, ite_eq_left edge, map_neg, map_add, map_sub,
      neg_mul, add_mul, sub_mul, sum_neg_distrib, sum_add_distrib, sum_sub_distrib, unit_sum]
    rw [add_comm, ← sub_eq_add_neg]
  simp [model, entries, edge]

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
