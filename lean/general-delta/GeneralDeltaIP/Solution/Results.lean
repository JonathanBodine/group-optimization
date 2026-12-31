import GeneralDeltaChallenges.Consequences
import GeneralDeltaIP.AfterPotential.Results
import GeneralDeltaIP.FlowTables.Results
import GeneralDeltaIP.FlowComplete.Results

/-! # Strongly polynomial integer programming for each fixed determinant bound -/

namespace GroupOptimization.GeneralDeltaIP

theorem Terminals.flowPricing : Terminals.FlowPricing := Flow.fromTables Flow.tablePricing

theorem Pricing.binarySolver : Pricing.BinarySolver :=
  (Terminals.afterPotential Terminals.flowPricing).1

theorem Pricing.remaining : Pricing.Remaining :=
  (Terminals.afterPotential Terminals.flowPricing).2.1

theorem distanceSolver : DistanceSolver :=
  (Terminals.afterPotential Terminals.flowPricing).2.2.1

/-- The fixed-bound challenge, without a supplied distance or comparison. -/
theorem generalDelta : GeneralDelta :=
  (Terminals.afterPotential Terminals.flowPricing).2.2.2.1

theorem replaySolvers : ReplaySolvers :=
  (Terminals.afterPotential Terminals.flowPricing).2.2.2.2.1

theorem fractionalSolvers : FractionalSolvers :=
  (Terminals.afterPotential Terminals.flowPricing).2.2.2.2.2

end GroupOptimization.GeneralDeltaIP
