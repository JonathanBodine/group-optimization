import GeneralDeltaIP.ArmRounding.Mixture

/-! # Paired arm rounding and equal midpoint readings -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

/-- Round once in the entire kernel and use the complement to preserve
the total exactly, including on unbounded auxiliary coordinates. -/
theorem armRounding : ArmRounding := by
  intro n h ι T F J π tu full u v hu hv t lo hi q read
  obtain ⟨w, ker, close⟩ := round_kernel tu full _ (armMix_kernel hu hv t)
  have other : T *ᵥ (u + v - w) = 0 := by
    rw [mulVec_sub, mulVec_add, hu.ker, hv.ker, ker, add_zero, sub_zero]
  have rest := armMix_complement close
  have eq : w ∘ π = q := funext fun i ↦ armMix_exact close _ (read i)
  refine ⟨w, u + v - w, hu.of_round hv lo hi ker close, hv.of_round hu lo hi other rest,
    add_sub_cancel _ _, eq, ?_, close, rest⟩
  rw [← eq]
  rfl

/-- When the endpoint readings sum to twice q, a pair of lifts with
the same reading q preserves the sum and stays close to the midpoint. -/
theorem ArmRounding.midpoint (rounding : ArmRounding) {n h : ℕ} {ι : Type}
    {T : Matrix (Fin h) (Fin n) ℤ} {F J : Finset (Fin n)} (π : ι → Fin n)
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    {u v : Fin n → ℤ} (hu : ArmLift T F J u) (hv : ArmLift T F J v)
    {q : ι → ℤ} (read : u ∘ π + v ∘ π = (2 : ℤ) • q) :
    ∃ w w', ArmLift T F J w ∧ ArmLift T F J w' ∧ w + w' = u + v ∧
      w ∘ π = q ∧ w' ∘ π = q ∧
      (∀ i, |armMix u v (1 / 2) i - (w i : ℝ)| < 1) ∧
      ∀ i, |armMix u v (1 / 2) i - (w' i : ℝ)| < 1 := by
  have mid (i) : armMix u v (1 / 2) (π i) = (q i : ℝ) := by
    have int : u (π i) + v (π i) = 2 * q i := congrFun read i
    have real : (u (π i) : ℝ) + v (π i) = 2 * q i := by exact_mod_cast int
    simp [armMix, realGain]
    linarith
  obtain ⟨w, w', hw, hw', sum, eq, eq', close, rest⟩ :=
    rounding T F J π tu full u v hu hv (1 / 2) (by norm_num) (by norm_num) q mid
  rw [read, two_smul, add_sub_cancel_right] at eq'
  have symm : armMix v u (1 / 2) = armMix u v (1 / 2) := by
    unfold armMix
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_comm]
  rw [symm] at rest
  exact ⟨w, w', hw, hw', sum, eq, eq', close, rest⟩

end GroupOptimization.GeneralDeltaIP.Gain
