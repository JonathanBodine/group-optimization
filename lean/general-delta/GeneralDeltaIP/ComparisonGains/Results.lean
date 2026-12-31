import GeneralDeltaChallenges.ComparisonGains
import GeneralDeltaIP.ComparisonGains.Minors
import GeneralDeltaIP.Intersection.Results
import GeneralDeltaIP.GainRows.Results
import GeneralDeltaIP.GainPivot.Results

/-! # Bounded gain equations for the sum with a nearby space -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Binary Cap Intersection

theorem comparisonGains : ComparisonGains := by
  intro N h D k L R b hL hR hd T C
  have hu : rho (L ⊔ R) ≤ C := by
    refine ((max_le_iff.mp (distanceBound L R k hd)).2).trans ?_
    rw [show C = (2 * k).choose k * D ^ 2 from rfl, sq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hR
  obtain ⟨r, hdim, W, hw, hs, J, hj, hsmall⟩ := gain_rows b D C le_sup_right hR hu
  have hr : r ≤ k := by
    have := (presents_rows b).dim
    have := Submodule.finrank_sup_add_finrank_inf_eq L R
    unfold distance at hd
    omega
  refine ⟨r, hr, hdim, W, ?_⟩
  intro d A
  have hspan : Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) = L ⊔ R := hs
  have hc : 0 < C := (rho_pos _).trans_le hu
  have hp : 0 < D := (rho_pos _).trans_le hR
  have hdD : D ≤ d := (Nat.le_mul_of_pos_left _ hc).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos C) r))
  have hmax (I) : (A.submatrix id I).det.natAbs ≤ d := by
    have hcap : rho (Display.space (A.map (Int.castRingHom ℚ))) ≤ C := by
      unfold Display.space
      rw [hspan]
      exact hu
    apply (full_minor_le_of_pivot A hcap J hj I).trans
    unfold d
    rw [Nat.mul_assoc C D (C.factorial ^ r)]
    exact Nat.mul_le_mul_left _ hsmall
  refine ⟨hp.trans_le hdD, hw, hs, ?_, fun I => (maximal_bound b I).trans (hR.trans hdD),
    hmax, fullGains_of_pivot T W J d hj (hmax J)⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact hdim

end GroupOptimization.GeneralDeltaIP.Gain
