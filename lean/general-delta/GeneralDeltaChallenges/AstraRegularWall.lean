import GeneralDeltaChallenges.Paper3GridWall
import GeneralDeltaChallenges.Width

/-! # Small shores, grid minors and wall projections in §7 -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations GroupOptimization.GeneralDeltaIP.Flag

/-- 7.13. No positivity condition on the control function is needed. -/
def SmallSides : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (s : ℕ → ℕ) (w : ℕ),
    2 ≤ Nat.card E → Monotone s → Minimum.Controlled U s → branchWidth U ≤ w →
      Nat.card E ≤ 3 * s w

/-- 7.14. Grid indices count unit squares per side. -/
def GridGrowth : Prop :=
  ∀ s : ℕ → ℕ, Monotone s → ∀ m : ℕ, ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E), b ≤ Nat.card E →
      Minimum.Controlled U s → HasMinor U (Grid.gradient m)

/-- 7.15. The dual is allowed to contain arbitrary clique minors. -/
def Walls : Prop :=
  ∀ k r : ℕ, 4 ≤ r → ∃ n : ℕ, ∀ {E : Type} [Fintype E] (U : Space E) (m : ℕ),
    n ≤ m → nonregularity U ≤ k → HasMinor U (Grid.gradient m) →
      Wall.WallOn U r ∨ Wall.WallOn (dual U) r

end GroupOptimization.GeneralDeltaIP.Astra.Regular
