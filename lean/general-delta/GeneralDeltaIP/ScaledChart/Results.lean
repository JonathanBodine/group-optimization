import GeneralDeltaIP.ScaledChart.Minors
import GeneralDeltaIP.ScaledChart.Shape
import GeneralDeltaIP.Intersection.Shared
import GeneralDeltaIP.Nested.Results

/-! # A factorial-scaled chart of a saturated basis -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Module Saturation Intersection

theorem scaled_chart {E J : Type} [Fintype E] [Fintype J] [DecidableEq J]
    {U : Submodule ℚ (E → ℚ)} (b : Basis J ℤ (integralPoints U)) (I : J → E) (C : ℕ)
    (hcap : Cap.rho U ≤ C) (hpivot : ((display b).submatrix id I).det ≠ 0) :
    ∃ P : Matrix J E ℤ,
      P.map (Int.castRingHom ℚ) =
        (C.factorial : ℚ) • (((display b).submatrix id I)⁻¹ * display b) ∧
      (∀ i j, |P i j| ≤ ((C.factorial * C : ℕ) : ℤ)) ∧
      P.submatrix id I = (C.factorial : ℤ) • 1 ∧
      Submodule.span ℚ (Set.range (P.map (Int.castRingHom ℚ)).row) = U := by
  let A := Matrix.of fun i ↦ (b i).val
  obtain ⟨P, he, hb⟩ := scaled_of_minors A I C
    (fun f ↦ (maximal_bound b f).trans hcap) hpivot
  refine ⟨P, he, hb, chart_pivot (display b) I hpivot he, ?_⟩
  have hc : (C.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos C).ne'
  rw [he]
  exact (chart_span (display b) _ hpivot hc).trans (display_span b)

theorem scaledChart : ScaledChart := @scaled_chart

end GroupOptimization.GeneralDeltaIP.Gain
