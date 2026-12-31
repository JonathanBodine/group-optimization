import GeneralDeltaChallenges.TwoGains

/-!
# Supplied comparisons with any fixed number of additional gains

The rational comparison is an input to these algorithms. Finding a
suitable comparison given only the original instance is a separate task.
-/

namespace GroupOptimization.GeneralDeltaIP

def Gain.SuppliedAll : Prop :=
  ∀ D g k a, 0 < D → Gain.SuppliedAt D g k a

def Pricing.GuidedAll : Prop :=
  ∀ D g k a, 0 < D → Pricing.GuidedAt D g k a

def GuidedIP : Prop := ∀ Δ k a, 1 ≤ Δ → WithGuide Δ k a

def FinderReduction : Prop :=
  (∀ Δ : ℕ, 4 ≤ Δ → ∃ k a, GuideFinder Δ k a) → GeneralDelta

end GroupOptimization.GeneralDeltaIP
