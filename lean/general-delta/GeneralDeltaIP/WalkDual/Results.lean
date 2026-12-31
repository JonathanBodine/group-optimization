import GeneralDeltaIP.WalkDual.Columns

/-! # Routing the dual certificate on the two parity layers -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Matrix Finset WalkLP
open scoped Classical

theorem routed : Routed := by
  intro V _ G A w Z cert
  refine ⟨?_, ?_, ?_⟩
  · intro z
    refine ⟨cert.nonneg (.inl z), ?_, ?_⟩
    · intro u v
      unfold traffic
      split
      · exact cert.nonneg (.inr (z,u,v))
      · exact le_rfl
    · intro u
      have eq := congrFun cert.dual (.inr (z,u))
      rw [node_column] at eq
      simp only [model, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, mul_zero] at eq
      omega
  · intro x
    have eq := congrFun cert.dual (.inl x)
    rw [price_column] at eq
    simpa [model] using eq
  · have c : (model G A w).c ⬝ᵥ Z.x = -(w ⬝ᵥ fares Z) := by
      simp [model, dotProduct, Fintype.sum_sum_type, fares]
    have b : (model G A w).b ⬝ᵥ Z.y = (-2) * ∑ z, amount Z z := by
      simp [model, dotProduct, Fintype.sum_sum_type, amount, mul_sum]
    have eq := cert.tight
    rw [c, b, mul_neg, neg_mul, mul_neg, neg_inj] at eq
    rw [eq, ← mul_assoc, mul_comm (Z.p : ℤ)]

end GroupOptimization.GeneralDeltaIP.Stable
