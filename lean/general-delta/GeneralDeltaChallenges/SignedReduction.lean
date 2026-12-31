import GeneralDeltaChallenges.ReadingProgram

/-! # Binary regularity of grounded signed readings -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

/-- The saturated binary reduction of the reading space is regular. -/
def SignedReduction : Prop :=
  ∀ {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ),
    (∀ e, Simple (A e)) → grounded A → d₂ (space A) = 0

end GroupOptimization.GeneralDeltaIP.Gain.Reading
