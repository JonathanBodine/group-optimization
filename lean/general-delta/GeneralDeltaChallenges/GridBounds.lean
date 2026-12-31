import GeneralDeltaChallenges.Grid
import GeneralDeltaChallenges.Models
import GeneralDeltaChallenges.LinearWidth
import GeneralDeltaChallenges.Width

/-! # Quantitative grid exclusion and the large-width step

The parameter n counts unit squares along one side. The N-grid in
5e987f30909656d4 uses N = n + 1 vertices in that direction.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Cap Saturation Triangular

def LowerBounds : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (n : ℕ),
    HasMinor U (gradient n) → n ≤ 4 * linearWidth U ∧ n ≤ 6 * branchWidth U

/-- First assertion of 5e987f30909656d4, separately quantified at all caps. -/
def ExcludedBound : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 3 ≤ n → ∃ w : ℕ,
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D → ¬ HasMinor (modTwo L) (gradient n) → branchWidth (modTwo L) ≤ w

/-- The same finite rational space works in the two polarities. -/
def LargeGrids : Prop :=
  ¬ BoundedDistance →
    ∃ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D ∧ Monotone g ∧ (∀ t, 0 < g t) ∧
    ∀ k n : ℕ, 3 ≤ n → ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D ∧
      ∀ U ∈ ({modTwo L, dual (modTwo L)} : Set (Submodule (ZMod 2) (ι → ZMod 2))),
        k ≤ regularDistance U ∧ tau U ≤ Nat.log 2 D ∧ Minimum.Controlled U g ∧
          k ≤ branchWidth U ∧ HasMinor U (gradient n)

def Extraction : Prop := ExcludedBound → LargeGrids

end GroupOptimization.GeneralDeltaIP.Grid
