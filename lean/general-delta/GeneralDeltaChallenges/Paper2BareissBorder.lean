import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Theorem 2.4(2), bordering by a final row

We index the number of rows by `m`, so the manuscript's `n` is `m+1`.
The two changes to zero-based indices in the cofactor sign cancel.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Matrix

variable {m : ℕ}

noncomputable def border (M : Matrix (Fin m) (Fin (m+1)) ℝ) (u : Fin (m+1) → ℝ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin (m+1) → ℝ) M.row u)

noncomputable def cofactors (M : Matrix (Fin m) (Fin (m+1)) ℝ) (j : Fin (m+1)) : ℝ :=
  (-1) ^ (m + j.val) * (M.submatrix id j.succAbove).det

def Bordering : Prop :=
  ∀ {m : ℕ} (M : Matrix (Fin m) (Fin (m+1)) ℝ),
    (m = 0 → cofactors M = 1) ∧
    (∀ u, (border M u).det = u ⬝ᵥ cofactors M) ∧
    M *ᵥ cofactors M = 0 ∧
    (M.rank = m →
      LinearMap.ker (toLin' M) = Submodule.span ℝ {cofactors M} ∧
      cofactors M ≠ 0 ∧
      (M.IsTotallyUnimodular → ∀ j,
        cofactors M j = 0 ∨ cofactors M j = 1 ∨ cofactors M j = -1))

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
