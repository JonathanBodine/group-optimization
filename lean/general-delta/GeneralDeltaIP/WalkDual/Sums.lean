import GeneralDeltaChallenges.WalkLP

/-! # Collecting the two endpoint contributions of every arc -/

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

private theorem incoming (c : V → ℤ) (f : V → V → ℤ) :
    ∑ i, ∑ j, c j * f i j = ∑ i, ∑ j, c i * f j i := by
  rw [sum_comm]

theorem net_sum (c : V → ℤ) (f : V → V → ℤ) :
    ∑ i, ∑ j, (c i - c j) * f i j = ∑ i, c i * ∑ j, (f i j - f j i) := by
  simp only [sub_mul, mul_sum, mul_sub, sum_sub_distrib]
  rw [incoming c f]

theorem incident_sum (c : V → ℤ) (f : V → V → ℤ) :
    ∑ i, ∑ j, (c i + c j) * f i j = ∑ i, c i * ∑ j, (f i j + f j i) := by
  simp only [add_mul, mul_sum, mul_add, sum_add_distrib]
  rw [incoming c f]

theorem node_sum (x : V) (f : Node V → ℤ) :
    ∑ u : Node V, unit u.1 x * f u = ∑ b, f (x,b) := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum]
  simp [unit, ite_mul]

theorem pair_sum (z : V) (u : Node V) (f : V → Node V → ℤ) :
    ∑ i, ∑ v, unit (i,v) (z,u) * f i v = f z u := by
  have eval : ∑ w : V × Node V, unit w (z,u) * f w.1 w.2 = f z u := by
    simp [unit, ite_mul]
  rw [Fintype.sum_prod_type] at eval
  exact eval

theorem root_sum (z : V) (u : Node V) (b : Bool) (p : V → ℤ) :
    ∑ i, unit (i,(i,b)) (z,u) * p i = if u = (z,b) then p z else 0 := by
  rw [sum_eq_single z]
  · simp [unit, ite_mul, eq_comm]
  · intro i _ hi
    simp [unit, hi]
  · simp

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
