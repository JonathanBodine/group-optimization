import GeneralDeltaIP.FiberCode.Loop
import GeneralDeltaIP.FiberCode.Search
import GeneralDeltaIP.FiberCost.Results

/-! # Compiled reduction from exact gains to gain residues -/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem factorReduction : FactorReduction :=
  fun _ R M good h ↦ searchReduction _ (decisionReduction _ R M good h)

theorem exactPricing : ExactPricing :=
  fun _ R M good h ↦ costReduction _ (factorReduction _ R M good h)

end GroupOptimization.GeneralDeltaIP.Gain
