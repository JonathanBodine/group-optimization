import GeneralDeltaChallenges.Main

/-! # Binary column rank of a promised inequality matrix -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

/-- Reduction modulo two loses at most a logarithmic number of independent
columns in the original presentation. -/
def ColumnLoss : Prop :=
  ∀ {D : ℕ} (I : Instance), I.Promised D →
    I.n ≤ (I.A.map (Int.castRingHom (ZMod 2))).rank + Nat.log 2 D

end GroupOptimization.GeneralDeltaIP.Gain.Reading
