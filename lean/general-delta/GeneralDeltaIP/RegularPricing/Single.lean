import GeneralDeltaIP.RegularPricing.Results
import GeneralDeltaIP.SingleGain.Results
import GeneralDeltaIP.GainPivot.Results

/-! # Unconditional exact pricing for one additional row on a TU system -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

theorem cap_one_of_tu {n h : ℕ} (T : Matrix (Fin h) (Fin n) ℤ)
    (ht : T.IsTotallyUnimodular) (hf : LinearIndependent ℚ (overQ T).row) :
    Cap.AtMost (Cap.rowSpace T) 1 := by
  refine ⟨h,T,⟨hf,rfl⟩,fun I ↦ (Nat.div_le_self _ _).trans ?_⟩
  obtain ⟨s,he⟩ := (isTotallyUnimodular_iff_fintype _).mp ht (Fin h) id I
  unfold Cap.magnitude
  rw [← he]
  cases s <;> decide

theorem SingleData.regular {J : Task} {M g d : ℕ} (h : SingleData M g d J) :
    RegularData 1 M g d d J := by
  obtain ⟨K,hK⟩ := h.pivot
  refine ⟨h.rank.le,h.entry,h.target,h.order,h.full,cap_one_of_tu _ h.tu h.full,?_,
    fullGains_of_pivot _ _ K d hK (h.bound K)⟩
  have one {n p r : ℕ} (T : Matrix (Fin p) (Fin n) ℤ) (W : Matrix (Fin r) (Fin n) ℤ)
      (hr : r = 1) (ht : T.IsTotallyUnimodular) (hf : LinearIndependent ℚ (overQ T).row)
      (hb : ∀ I, ((fromRows T W).submatrix id I).det.natAbs ≤ d) : Splits T W d := by
    subst r
    exact singleGain T W ht hf hb
  exact one _ _ h.rank h.tu h.full h.bound

theorem singlePricing : SinglePricing :=
  fun M g d hd ↦ (regularPricing 1 M g d d hd hd).mono fun _ h ↦ h.regular

end GroupOptimization.GeneralDeltaIP.Gain
