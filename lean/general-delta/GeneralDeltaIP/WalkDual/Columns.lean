import GeneralDeltaIP.WalkDual.Sums

/-! # The two types of columns of the walk LP -/

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Matrix Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V)

theorem node_column (z : V) (u : Node V) :
    ((model G A w).Aᵀ *ᵥ Z.y) (.inr (z,u)) =
      ((if u = (z,true) then amount Z z else 0) - (if u = (z,false) then amount Z z else 0)) +
        ∑ v, (traffic G A Z z u v - traffic G A Z z v u) := by
  simp only [model, mulVec, dotProduct, transpose_apply, of_apply]
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [entries, sub_mul, sum_sub_distrib]
    exact congrArg₂ (· - ·) (root_sum z u true (amount Z)) (root_sum z u false (amount Z))
  · let f (i : V) (v : Node V) := ∑ s, (traffic G A Z i v s - traffic G A Z i s v)
    change _ = f z u
    rw [Fintype.sum_prod_type, ← pair_sum z u f]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (net_sum (fun v ↦ unit (i,v) (z,u)) (traffic G A Z i))
    refine sum_congr rfl fun v _ ↦ sum_congr rfl fun s _ ↦ ?_
    by_cases edge : arc G A v s <;> simp [entries, traffic, edge]

theorem price_column (x : V) :
    ((model G A w).Aᵀ *ᵥ Z.y) (.inl x) = -Capacity (traffic G A Z) x := by
  simp only [model, mulVec, dotProduct, transpose_apply, of_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Capacity, ← sum_neg_distrib]
  simp only [entries, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun i _ ↦ ?_
  let f (v : Node V) := ∑ s, (traffic G A Z i v s + traffic G A Z i s v)
  change _ = -∑ b, f (x,b)
  rw [Fintype.sum_prod_type, ← node_sum x f]
  have inc := incident_sum (fun v : Node V ↦ unit v.1 x) (traffic G A Z i)
  refine Eq.trans ?_ (congrArg Neg.neg inc)
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun s _ ↦ ?_
  by_cases edge : arc G A v s
  · simp only [traffic, ite_eq_left edge, neg_mul]
  · simp [traffic, edge]

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
