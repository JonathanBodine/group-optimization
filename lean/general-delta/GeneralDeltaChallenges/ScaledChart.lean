import GeneralDeltaChallenges.Nested
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Factorial.Basic

/-! # Bounded integral coordinates at a prescribed pivot

In the chart construction of fact f3643ab20b20508c the pivot columns are
fixed in advance. The factorial of the cap clears all denominators.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Module Saturation

def ScaledChart : Prop :=
  ∀ {E J : Type} [Fintype E] [Fintype J] [DecidableEq J] {U : Submodule ℚ (E → ℚ)}
    (b : Basis J ℤ (integralPoints U)) (I : J → E) (C : ℕ),
    let M := Matrix.of fun i j ↦ ((b i).val j : ℚ)
    let B := M.submatrix id I
    Cap.rho U ≤ C → B.det ≠ 0 →
    ∃ P : Matrix J E ℤ,
      P.map (Int.castRingHom ℚ) = (C.factorial : ℚ) • (B⁻¹ * M) ∧
      (∀ i j, |P i j| ≤ ((C.factorial * C : ℕ) : ℤ)) ∧
      P.submatrix id I = (C.factorial : ℤ) • 1 ∧
      Submodule.span ℚ (Set.range (P.map (Int.castRingHom ℚ)).row) = U

end GroupOptimization.GeneralDeltaIP.Gain
