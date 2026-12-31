import GeneralDeltaChallenges.Nested
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Factorial.Basic

/-! # Bounded gain rows extending a given lattice basis

The matrix construction of fact f3643ab20b20508c retains the rows of the
smaller space and controls a nonzero full minor after adjoining the gains.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Saturation

def GainRows : Prop :=
  ∀ {N h : ℕ} {R U : Submodule ℚ (Fin N → ℚ)}
    (b : Basis (Fin h) ℤ (integralPoints R)) (D C : ℕ),
    R ≤ U → Cap.rho R ≤ D → Cap.rho U ≤ C →
    let T := Matrix.of fun i j ↦ (b i).val j
    ∃ r : ℕ, h + r = finrank ℚ U ∧ ∃ W : Matrix (Fin r) (Fin N) ℤ,
      (∀ i j, |W i j| ≤ ((C.factorial * C : ℕ) : ℤ)) ∧
      Submodule.span ℚ (Set.range ((fromRows T W).map (Int.castRingHom ℚ)).row) = U ∧
      ∃ J : Fin h ⊕ Fin r → Fin N,
        ((fromRows T W).submatrix id J).det ≠ 0 ∧
        ((fromRows T W).submatrix id J).det.natAbs ≤ D * C.factorial ^ r

end GroupOptimization.GeneralDeltaIP.Gain
