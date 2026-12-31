import GeneralDeltaChallenges.Coupled
import GeneralDeltaChallenges.KernelGuide

/-! # Splitting, pricing and optimization with two extra gains

The input includes an independent TU comparison on the original
row labels. The bound on its distance from the left kernel can be
any fixed integer. The determinant cap can also be any fixed integer.
-/

namespace GroupOptimization.GeneralDeltaIP

def TwoGainIP : Prop :=
  ∀ Δ k, 1 ≤ Δ → WithGuide Δ k 2

def TwoGainRoute : Prop :=
  (∀ Δ : ℕ, 4 ≤ Δ → ∃ k, GuideFinder Δ k 2) → GeneralDelta

namespace Gain

def TwoSplitting : Prop := ∀ d : ℕ, 0 < d → TUSplitting 2 d

def GeneralViaCenter : Prop := CenteredPacking → GeneralSplitting ∧ GeneralLift

end Gain

end GroupOptimization.GeneralDeltaIP
