module

public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Planar

/-- Lemma G.3. Y vanishes on the top row and right column. Extending by zero beyond
these sides represents each function on the corners exactly once. -/
def Normalized (p m : ℕ) (Y : ℕ × ℕ → ℝ) : Prop :=
  ∀ r a, p ≤ r ∨ m ≤ a → Y (r, a) = 0

end GroupOptimization.DeltaModularIP.Planar
