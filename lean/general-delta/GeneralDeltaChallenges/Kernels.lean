import GeneralDeltaChallenges.Reduction

/-! # Comparing the two distance promises

The fixed cap in c9bda9ed600fb6d0 and the maximal-minor bound on the
inequality input of 9e0a563e0a7abc2f(2) give the same set of attainable
binary distances. In particular we can keep the very same threshold.
-/

namespace GroupOptimization.GeneralDeltaIP

def KernelEquivalence : Prop :=
  ∀ D a : ℕ,
    (∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L D → d₂ L ≤ a) ↔
      (∀ I : Instance, I.Promised D → d₂ I.kernel ≤ a)

end GroupOptimization.GeneralDeltaIP
