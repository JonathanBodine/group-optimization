import GeneralDeltaChallenges.Panel

/-! # Rational charts with odd denominators

For the coordinates in the replacement argument of c9bda9ed600fb6d0,
any basis of the binary reduction gives a rational chart on the same
labels. Its rows have odd lifts with the same unit readings.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.OddChart

open Module Replication Saturation

/-- A normalized display realizing the prescribed binary coordinates. -/
def At {X : Type} {n : ℕ} (L : Submodule ℚ (X → ℚ)) (J : Fin n → X) : Prop :=
  ∃ A : Matrix (Fin n) X ℚ, A.submatrix id J = 1 ∧ Display.space A = L ∧
    (∀ i, ∃ x ∈ modTwo L, OddLift (A.row i) x ∧
      ∀ j, x (J j) = if i = j then 1 else 0) ∧
    Set.InjOn (read ℚ J) (↑L) ∧ Set.InjOn (read (ZMod 2) J) (↑(modTwo L))

/-- A chart exists and can be prescribed at every binary coordinate basis. -/
def Chart : Prop :=
  ∀ {X : Type} [Fintype X] (L : Submodule ℚ (X → ℚ)) {n : ℕ}, finrank ℚ L = n →
    (∃ J : Fin n → X, At L J) ∧
    (∀ J : Fin n → X, (modTwo L).map (read (ZMod 2) J) = ⊤ → At L J)

end GroupOptimization.GeneralDeltaIP.OddChart
