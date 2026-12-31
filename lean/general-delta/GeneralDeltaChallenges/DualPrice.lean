import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Dual prices for finite mixtures with a prescribed mean

The dual threshold in the exact mixture LP of f3643ab20b20508c.
Eliminating the intercept leaves one rational price per gain coordinate.
The statement also covers infeasible means and an empty index set.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

def DualPrice : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (v : ι → Fin r → ℤ) (c : ι → ℤ) (t : Fin r → ℤ) (V : ℤ),
    (∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ j, ∑ i, w i * (v i j : ℝ) = (t j : ℝ)) → (V : ℝ) ≤ ∑ i, w i * (c i : ℝ)) ↔
    ∃ p : Fin r → ℚ, ∀ i, (V : ℚ) + ∑ j, p j * ((v i j : ℚ) - (t j : ℚ)) ≤ (c i : ℚ)

end GroupOptimization.GeneralDeltaIP.Gain
