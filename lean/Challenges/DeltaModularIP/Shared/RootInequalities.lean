module

public import Challenges.DeltaModularIP.SignedGraphs

/-!
# Root inequalities on the three kinds of trace domains
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.SignedCycles

open ResiduePatterns

/-- Lemma 12.2(ii) (Exchange property) and Theorem 12.5 (Planar three-terminal networks). The root
inequalities, including the case of two equal transfers. For the theorem only quadruples in Ω are
tested. -/
def RootInequalities {R : Type} [LinearOrder R] [Add R] (f : Triple → WithTop R)
    (Ω : Set Triple) (allFour : Bool) : Prop :=
  ∀ ξ ∈ Ω, ∀ z w, Transfer z → Transfer w → (z = w ∨ z ⬝ᵥ w = 1) → ξ + z + w ∈ Ω →
    (allFour = true → ξ + z ∈ Ω ∧ ξ + w ∈ Ω) →
    f (ξ + z) + f (ξ + w) ≤ f ξ + f (ξ + z + w)

end GroupOptimization.DeltaModularIP.SignedCycles

namespace GroupOptimization.DeltaModularIP.Planar

open ResiduePatterns

/-- Equation (G.1). Only quadruples of finite values are tested. -/
def RootInequalities (Ω : Finset Triple) (f : Triple → WithTop ℤ) : Prop :=
  SignedCycles.RootInequalities f ↑Ω true

end GroupOptimization.DeltaModularIP.Planar

namespace GroupOptimization.DeltaModularIP.StableBox

open ResiduePatterns

/-- Equation (16.1), the root inequalities of Theorem 16.1. Test the four finite
values for equal unit transfers or transfers of inner product one. -/
def RootInequalities (f : Triple → WithTop ℚ) : Prop :=
  SignedCycles.RootInequalities f {ξ | f ξ ≠ ⊤} true

end GroupOptimization.DeltaModularIP.StableBox
