import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Midpoint convexity on integer sites

The geometric interpolation step of 72704d8a4393e060. We only assume
midpoint convexity when the midpoint belongs to the integer lattice.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

def SiteConvexity : Prop :=
  ∀ (r : ℕ) (F : (Fin r → ℤ) → ℤ),
    (∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y) →
    ∀ {ι : Type} [Fintype ι] (v : ι → Fin r → ℤ) (a : ι → ℝ),
      (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      (∀ j, ∑ i, a i * (v i j : ℝ) = 0) →
      (F 0 : ℝ) ≤ ∑ i, a i * (F (((4 * (r + 1) : ℕ) : ℤ) • v i) : ℝ)

end GroupOptimization.GeneralDeltaIP.Gain
