import GeneralDeltaChallenges.Assembly
import GeneralDeltaIP.Clique.Assembly
import GeneralDeltaIP.Fractional.Results
import GeneralDeltaIP.Kernels.Results
import GeneralDeltaIP.Narrow.Route
import GeneralDeltaIP.RankError.Bound

/-! # Proved implications with conclusion GeneralDelta

The hypotheses of these theorems are explicit. The general theorem
itself remains open. Import individual leaves for independent work.
-/

namespace GroupOptimization.GeneralDeltaIP

theorem Pricing.BinarySolver.remaining (h : Pricing.BinarySolver) : Pricing.Remaining :=
  fun D hD a ↦ (Pricing.pricingEquivalence D D a).1.mp
    (h D D (by omega) (by omega) a)

theorem chartRoute : ChartRoute := by
  intro h
  apply Pricing.narrowRoute
  intro D hD
  obtain ⟨a,hr,hs⟩ := h D hD
  exact ⟨a,(kernelEquivalence D a).mp (RankError.chartBound.1 D a hr),hs⟩

theorem assembly : Assembly := by
  intro bound price
  have solve : GeneralDelta := by
    apply Pricing.narrowRoute
    intro D hD
    obtain ⟨a,ha⟩ := boundedDistanceAt_iff_kernels D |>.mp (bound D (by omega))
    exact ⟨a,ha,price D hD a⟩
  exact ⟨solve,fun D hD ↦ (replayEquivalence D).mpr (solve D hD),solve.fractional⟩

theorem cliqueRoute : CliqueRoute :=
  fun covers joins excluded price ↦
    (assembly (Clique.reduction covers joins excluded) price).1

end GroupOptimization.GeneralDeltaIP
