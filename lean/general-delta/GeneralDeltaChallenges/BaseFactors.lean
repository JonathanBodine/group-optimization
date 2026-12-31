import GeneralDeltaChallenges.FactorCases

/-! # The two pricing tasks for a single signed stack -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

/-- The equations prescribe the private and public totals. -/
def FlowPricing : Prop := ∀ q, priced (factor false q)

/-- The space of feasible differences is the row space of the stack. -/
def PotentialPricing : Prop := ∀ q, priced (factor true q)

def FromFactors : Prop :=
  FlowPricing → PotentialPricing →
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP.Terminals
