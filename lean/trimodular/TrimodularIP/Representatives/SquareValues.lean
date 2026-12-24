import TrimodularIP.Representatives.ExchangeBounds
import TrimodularIP.Representatives.SquareCircuits

/-!
# Evaluations on the balanced restriction, Appendix B.2, Step 1
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {V : Submodule ℝ (ι → ℝ)} {F : κ → ι → ℤ} {a b : κ}
  {h : ι → ℤ} {p : ℕ} {R : Triple →ₗ[ℝ] (ι → ℝ)}

/-- On the vertical direction the third color form evaluates to ±6.
In particular the two-color case is already excluded by this step. -/
theorem squareValue (hc : ExchangeControl V F p h) (hab : a ≠ b)
    (hs : OrdinarySquare V F a b R) (hn : Balanced V p h (rowSupport R)) :
    p = 3 ∧ |h ⬝ᵥ point R 0 0 1| = 6 := by
  have h₁ := hn _ hs.plus.elementary.mem (hs.point_support _ _ _)
  have h₂ := hn _ hs.minus.elementary.mem (hs.point_support _ _ _)
  have h₃ := hn _ hs.axis.elementary.mem (hs.point_support _ _ _)
  have ha (y z : ℤ) : F a ⬝ᵥ point R 1 y z ≠ 0 := by rw [hs.left_point]; decide
  have hb : F b ⬝ᵥ point R 1 1 (-1) ≠ 0 := by rw [hs.right_point]; decide
  have hb' : F b ⬝ᵥ point R 1 (-1) 0 ≠ 0 := by rw [hs.right_point]; decide
  have ho (j : κ) (hja : j ≠ a) : F j ⬝ᵥ point R 1 0 0 = 0 := by
    by_cases hjb : j = b
    · rw [hjb, hs.right_point]
    have bound : |F j ⬝ᵥ point R 0 0 1| ≤ 1 := hc.graphTU.unit _ hs.vertical (.inr j)
    have hz₁ := markCount_other hab (ha _ _) hb (hc.neutral_bound hs.plus h₁) hja hjb
    have hz₂ := markCount_other hab (ha _ _) hb' (hc.neutral_bound hs.minus h₂) hja hjb
    rw [hs.vertical_eq, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hz₁, hz₂] at bound
    have := abs_le.mp bound
    omega
  have hm : markCount F (point R 1 0 0) = 1 := by
    unfold markCount
    rw [sum_eq_single a, hs.left_point, abs_one]
    · exact fun j _ hj ↦ by rw [ho _ hj, abs_zero]
    · simp
  obtain ⟨hp, hh⟩ := hc.neutral_single hs.axis h₃ hm
  refine ⟨hp, ?_⟩
  rw [hs.vertical_eq, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hc.pair_zero hp hs.plus hab (ha _ _) hb, hc.pair_zero hp hs.minus hab (ha _ _) hb',
    sub_zero, sub_zero, abs_mul, hh]
  norm_num

end GroupOptimization.TrimodularIP.Representatives
