import GeneralDeltaChallenges.WallGeometry
import GeneralDeltaChallenges.Flags
import GeneralDeltaChallenges.Shore

/-!
# Binary grid minors and wall projections, Theorem 3.16(1–2)
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


/-- A uniform form of part (1). The grid has side length n+1 in vertices. -/
def BinaryGridGrowth : Prop :=
  ∀ g : ℕ → ℕ, Monotone g → ∀ n : ℕ, 4 ≤ n → ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E), b ≤ Nat.card E →
      Minimum.Controlled U g → HasMinor U (Grid.gradient n)

/-- Part (2), with a uniform threshold and only the dual clique exclusion. -/
def WallThreshold : Prop :=
  ∀ k p r : ℕ, 2 ≤ r → ∃ n : ℕ, ∀ {E : Type} [Fintype E] (U : Space E),
    nonregularity U ≤ k → ¬ HasMinor (dual U) (Clique.gradient p) →
      HasMinor U (Grid.gradient n) → Wall.WallOn U r ∨ Wall.WallOn (dual U) r

/-- Increasing indices and orders tending to infinity. -/
def GrowingWalls {E : ℕ → Type} (U : ∀ n, Space (E n)) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, ∃ r ≥ n, Wall.WallOn (U (f n)) r

def CommonPolarity : Prop :=
  ∀ {E : ℕ → Type} [∀ n, Fintype (E n)] (U : ∀ n, Space (E n)) (k p : ℕ),
    (∀ n, nonregularity (U n) ≤ k) →
    (∀ n, ¬ HasMinor (dual (U n)) (Clique.gradient p)) →
    (∀ r N : ℕ, ∃ n ≥ N, HasMinor (U n) (Grid.gradient r)) →
      GrowingWalls U ∨ GrowingWalls (fun n ↦ dual (U n))

def BinaryWall : Prop := BinaryGridGrowth ∧ WallThreshold ∧ CommonPolarity

end GroupOptimization.GeneralDeltaIP.Paper.S3
