import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Clique

/-! # Rational charts with odd denominators

For the coordinates in the replacement argument,
any basis of the binary reduction gives a rational chart on the same
labels. Its rows have odd lifts with the same unit readings.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.OddChart

open Module Replication Saturation

/-- A normalized display realizing the prescribed binary coordinates. -/
def At {X : Type} {n : ℕ} (L : Submodule ℚ (X → ℚ)) (J : Fin n → X) : Prop :=
  ∃ A : Matrix (Fin n) X ℚ, A.submatrix id J = 1 ∧ Display.space A = L ∧
    (∀ i, ∃ x ∈ modTwo L, OddLift (A.row i) x ∧
      ∀ j, x (J j) = if i = j then 1 else 0) ∧
    Set.InjOn (read ℚ J) (↑L) ∧ Set.InjOn (read (ZMod 2) J) (↑(modTwo L))

end GroupOptimization.DeltaModularIP.Shared.OddChart
