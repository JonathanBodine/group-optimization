import GeneralDeltaIP.Penalty.Bounds

/-! # Redistribution along a coordinate box -/

namespace GroupOptimization.GeneralDeltaIP.Gain

private theorem positive_part {x y z w : ℤ} (he : z + w = x + y)
    (hl : min x y ≤ z) (hu : z ≤ max x y) :
    max z 0 + max w 0 ≤ max x 0 + max y 0 := by omega

variable {N : ℕ} (I : Box N) (c x y z w : Fin N → ℤ)

/-- Move to two points of the coordinate interval with unchanged sum. -/
theorem violation_between (he : z + w = x + y)
    (h : ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) :
    violation I z + violation I w ≤ violation I x + violation I y := by
  unfold violation
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hs : z i + w i = x i + y i := congrFun he i
  have := h i
  rw [add_add_add_comm, add_add_add_comm (max (I.lower i - x i) 0)]
  exact add_le_add (positive_part (by omega) (by omega) (by omega))
    (positive_part (by omega) (by omega) (by omega))

theorem price_between (he : z + w = x + y)
    (h : ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) :
    price I c z + price I c w ≤ price I c x + price I c y := by
  have hn := norm_nonneg c
  unfold price
  rw [add_add_add_comm, add_add_add_comm (c ⬝ᵥ x), ← dotProduct_add,
    ← dotProduct_add, he, ← mul_add, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (violation_between I x y z w he h)
    (by omega))

theorem penalty : Penalty :=
  fun I c x ↦ ⟨lower_bound I c x,price_in I c x,price_out I c x,price_between I c x⟩

end GroupOptimization.GeneralDeltaIP.Gain
