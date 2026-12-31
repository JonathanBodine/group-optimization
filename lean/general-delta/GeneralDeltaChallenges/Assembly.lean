import GeneralDeltaChallenges.ChartBound
import GeneralDeltaChallenges.Clique
import GeneralDeltaChallenges.Fractional
import GeneralDeltaChallenges.Narrow
import GeneralDeltaChallenges.Replay

/-! # Replaceable inputs to the general theorem

The proof only needs pricing for a group bound equal to the cap, and only
at caps above three. A structural proof can give a uniform comparison,
a bound in binary charts, or the three inputs of the clique argument.
-/

namespace GroupOptimization.GeneralDeltaIP

/-- The common pricing input, independently of how a distance bound is obtained. -/
def Pricing.Remaining : Prop := ∀ D : ℕ, 4 ≤ D → ∀ a : ℕ, Pricing.NarrowAt D D a

/-- Only one threshold per remaining cap is actually needed. -/
def ChartRoute : Prop :=
  (∀ D : ℕ, 4 ≤ D → ∃ a : ℕ, RankError.ByRank D a ∧ Pricing.NarrowAt D D a) →
    GeneralDelta

/-- The fixed-cap comparison route with the two algorithmic extensions. -/
def Assembly : Prop :=
  BoundedDistance → Pricing.Remaining →
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

/-- The cases use the controlled family obtained by finite replacement. -/
def CliqueRoute : Prop :=
  Clique.Covers → Pair.JoinBound → Clique.Excluded → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP
