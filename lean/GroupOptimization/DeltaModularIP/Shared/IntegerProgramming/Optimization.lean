import GroupOptimization.DeltaModularIP.Shared.Flow.Repair
import GroupOptimization.DeltaModularIP.Shared.Terrain.AfterPotential

/-! # Strongly polynomial integer programming for each fixed determinant bound -/

namespace GroupOptimization.DeltaModularIP.Shared

theorem Terminals.flowPricing : Terminals.FlowPricing := Flow.fromTables Flow.tablePricing

theorem Pricing.binarySolver : Pricing.BinarySolver :=
  (Terminals.afterPotential Terminals.flowPricing).1

/-- The fixed-bound problem, without a supplied distance or comparison. -/
theorem solvableForAllBounds : SolvableForAllBounds :=
  (Terminals.afterPotential Terminals.flowPricing).2.2.2.1

/-- Arbitrary rank, rank-order minors, rational bounds and a rational objective. -/
theorem fractionalSolvers :
    ∀ Δ : ℕ, FractionalAt Δ :=
  (Terminals.afterPotential Terminals.flowPricing).2.2.2.2.2

end GroupOptimization.DeltaModularIP.Shared
