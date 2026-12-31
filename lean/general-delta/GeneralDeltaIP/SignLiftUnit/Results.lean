import GeneralDeltaChallenges.SignLift
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.Glue.Signing

/-! # Ternary lifts of binary words in a cap-one space -/

namespace GroupOptimization.GeneralDeltaIP.SignLift

open Matrix Submodule Binary.Glue Saturation

private theorem cast_activity {E K : Type} [Field K] {r : ℕ}
    (A : Matrix (Fin r) E ℤ) (u : Fin r → ℤ) :
    (fun e ↦ (activity A u e : K)) =
      ∑ i, (u i : K) • (A.map (Int.castRingHom K)).row i := by
  funext e
  simp [activity,Finset.sum_apply,row,mul_comm]

/-- A parity-preserving signing of the row coefficients gives a ternary
word. Its nonzero coordinates are exactly those of the prescribed word. -/
theorem unitLift : UnitLift := by
  intro E _ L cap y hy
  obtain ⟨r,A,_,pres,tu,_⟩ := exists_tu_presentation_of_atMost_one (Cap.rho_le_iff.mp cap)
  rw [← pres.2,(Binary.tu_lift tu).2,Binary.rowSpace,mem_span_range_iff_exists_fun] at hy
  obtain ⟨c,hc⟩ := hy
  choose x hx using fun i ↦ ZMod.intCast_surjective (c i)
  obtain ⟨u,same,small⟩ := (tu_iff_rows A).mp tu x
  have parity (i : Fin r) : (u i : ZMod 2) = c i := by
    rw [← hx i,ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := (same i).2
    omega
  have reduction : (fun e ↦ (activity A u e : ZMod 2)) = y := by
    rw [cast_activity]
    simp only [parity]
    exact hc
  refine ⟨fun e ↦ (activity A u e : ℚ),?_,fun e ↦ ?_⟩
  · rw [← pres.2,Cap.rowSpace,mem_span_range_iff_exists_fun]
    exact ⟨fun i ↦ (u i : ℚ),(cast_activity A u).symm⟩
  have eq : (activity A u e : ZMod 2) = y e := congrFun reduction e
  rw [← eq]
  rcases small e with h | h | h <;> simp [h]

end GroupOptimization.GeneralDeltaIP.SignLift
