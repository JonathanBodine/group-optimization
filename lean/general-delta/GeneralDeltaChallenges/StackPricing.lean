import GeneralDeltaChallenges.Supplied

/-! # Binary pricing with a bounded number of rows over a TU system -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

structure TUData (a M g d : ℕ) (J : Task) : Prop where
  rank : J.r ≤ a
  entry : ∀ i j, |J.W i j| ≤ (M : ℤ)
  target : ∀ i, |J.t i| ≤ ((J.n * M : ℕ) : ℤ)
  order : J.L.m ≤ g
  full : LinearIndependent ℚ (overQ J.T).row
  tu : J.T.IsTotallyUnimodular
  pivot : ∃ K, ((fromRows J.T J.W).submatrix id K).det ≠ 0
  bound : ∀ K, ((fromRows J.T J.W).submatrix id K).det.natAbs ≤ d

def StackPricing : Prop :=
  ∀ a M g d : ℕ, 0 < d → TUSplitting a d → UniformExact (TUData a M g d)

end GroupOptimization.GeneralDeltaIP.Gain
