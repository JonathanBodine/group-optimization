import GeneralDeltaChallenges.AfterComparison
import GeneralDeltaIP.Comparison.Results
import GeneralDeltaIP.Main

/-! # Consequences of the uniform comparison

The restoration implications follow with a constant depending just on
the cap. These corollaries place no residual restriction on the minors.
-/

namespace GroupOptimization.GeneralDeltaIP

theorem Core.restoration : Core.Restoration := by
  intro D hD _
  obtain ⟨a,ha⟩ := boundedDistance D hD
  exact ⟨a,fun L h _ ↦ ha L (Cap.rho_le_iff.mp h)⟩

theorem Core.testedBound : Core.TestedBound := Core.restoration.tested

theorem Three.restoration : Three.Restoration := Three.of_all Core.restoration

theorem afterComparison : AfterComparison := assembly boundedDistance

end GroupOptimization.GeneralDeltaIP
