import GeneralDeltaChallenges.Halving
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Full gains from one bounded pivot

The gain-sublattice condition used in fact f3643ab20b20508c follows
from a single nonzero maximal minor of the stacked equations and gains.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

def GainPivot : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (J : Fin h ⊕ Fin r → Fin N) (d : ℕ),
    ((fromRows T W).submatrix id J).det ≠ 0 →
    ((fromRows T W).submatrix id J).det.natAbs ≤ d → FullGains T W d

end GroupOptimization.GeneralDeltaIP.Gain
