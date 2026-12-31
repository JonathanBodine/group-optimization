import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi

namespace GroupOptimization.GeneralDeltaIP.Terrain

def SmallDiagonal : Prop :=
  ∀ (a : ℕ) (δ B : ℝ), 0 < δ → 0 ≤ B → ∃ t : ℕ, ∀ {r : ℕ}, r ≤ a →
    ∀ (f : Fin t → (Fin r → ℝ) →ₗ[ℝ] ℝ) (e : Fin t → Fin r → ℝ),
      (∀ i, ∑ j, |f i (e j)| ≤ B) → ∃ i, f i (e i) ≤ δ

end GroupOptimization.GeneralDeltaIP.Terrain
