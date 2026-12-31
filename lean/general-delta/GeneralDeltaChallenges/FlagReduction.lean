import GeneralDeltaChallenges.Structural

/-! # Passing from flags to a cap-dependent bound -/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation GroupOptimization.GeneralDeltaIP.Flag

/-- The arithmetic estimate in 2adcffdd0703a29d(2), including the rounding. -/
def CappedFlags : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : ℕ) (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L D →
    nonregularity (modTwo L) ≤ 2 ^ (Nat.log 2 D + 1) - 2 ∧
      2 ^ (Nat.log 2 D + 1) - 2 ≤ 2 * D - 2

/-- The binary bound g(k) ≤ a stated without an extended-natural supremum. -/
def FlagDistance (k a : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
    nonregularity U ≤ k → regularDistance U ≤ a

/-- A sufficient binary hypothesis for bounded comparison, 2adcffdd0703a29d(4). -/
def FlagReduction : Prop :=
  (∀ k : ℕ, ∃ a : ℕ, FlagDistance k a) → BoundedDistance

end GroupOptimization.GeneralDeltaIP
