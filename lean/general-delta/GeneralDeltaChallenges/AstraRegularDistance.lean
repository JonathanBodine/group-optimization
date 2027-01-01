import GeneralDeltaChallenges.Paper3Cells
import GeneralDeltaChallenges.Paper3Width

/-! # The four distance reductions of Theorem 6.10 -/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Paper.S3 GroupOptimization.GeneralDeltaIP.Flag

/-- A is the kernel of the old matrix. The extra rows act by f, so the
new kernel is exactly the intersection. No evenness is assumed. -/
def Stacked : Prop :=
  ∀ k a : ℕ, ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M]
    (U A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    nonregularity U ≤ k → dual U = A ⊓ LinearMap.ker f → regularDistance (dual A) ≤ a →
    (∀ x, Pair.Elementary A x → Nat.card (Function.support (f x)) ≤ 2) →
    regularDistance U ≤ b

def DistanceReductions : Prop := InternalCells ∧ LinearDistance ∧ Stacked

end GroupOptimization.GeneralDeltaIP.Astra.Regular
