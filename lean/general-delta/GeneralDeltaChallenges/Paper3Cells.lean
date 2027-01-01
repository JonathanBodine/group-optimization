import GeneralDeltaChallenges.CellMinor
import GeneralDeltaChallenges.FlagInternal
import GeneralDeltaChallenges.Width
import GeneralDeltaChallenges.Relations

/-! # Internally four-connected minors and triangle displays (Proposition 3.7(2)) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations GroupOptimization.GeneralDeltaIP.Flag

/-- In column-sum notation, Y consists of sums with vanishing private
parts. The cells are independent on Y and the public values of Y within
each cell use at most three vertices. All column dependencies are exactly
those sums in Y whose public value also vanishes. -/
def TriangleDisplay {E C : Type} [Fintype E] (R : Space E) (t : E → C) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Pair.Cells Y t f ∧ dual R = Y ⊓ LinearMap.ker f

def InternalCells : Prop :=
  ∀ k a : ℕ, ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k →
    (InternalTest U a ∨
      ∃ (C : Type) (_ : Fintype C) (t : E → C) (R : Space E),
        TriangleDisplay R t ∧ distance U R ≤ a ∧
        ∀ c, regularDistance (project R (t ⁻¹' {c})) ≤ a ∨
          branchWidth (project R (t ⁻¹' {c})) ≤ a) →
    regularDistance U ≤ b

end GroupOptimization.GeneralDeltaIP.Paper.S3
