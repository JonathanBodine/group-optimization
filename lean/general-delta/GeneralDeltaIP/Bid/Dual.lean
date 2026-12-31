import GeneralDeltaChallenges.Bid

/-! # Comparing to an integral candidate at the two certificate scales -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset Matrix

theorem probe {I J : Type} [Fintype I] [Fintype J] {L : FiniteLP.Problem I J}
    {Z : FiniteLP.Witness I J} (cert : L.Cert Z) (x : J → ℤ) (ok : L.A *ᵥ x ≤ L.b) :
    (Z.p : ℤ) * (L.c ⬝ᵥ x) ≤ L.c ⬝ᵥ Z.x := by
  have dual : (Z.q : ℤ) * (L.c ⬝ᵥ x) ≤ L.b ⬝ᵥ Z.y := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← cert.dual, mulVec_transpose,
      ← dotProduct_mulVec, dotProduct_comm L.b Z.y]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ok i) (cert.nonneg i)
  have qpos : 0 < (Z.q : ℤ) := by exact_mod_cast cert.denom
  apply le_of_mul_le_mul_left _ qpos
  rw [mul_left_comm, cert.tight]
  exact mul_le_mul_of_nonneg_left dual (Int.natCast_nonneg _)

end GroupOptimization.GeneralDeltaIP.Stable.Bid
