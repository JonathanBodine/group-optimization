import GeneralDeltaChallenges.SingleGain
import GeneralDeltaIP.Cap.Presentation
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBound

/-! # Bounding a primitive circuit evaluation by a single enlarged minor -/

namespace GroupOptimization.GeneralDeltaIP.Gain.CircuitGain

open Matrix GroupConstrainedIP MinorBounds RowBound

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {q : Fin N → ℤ}

/-- Paper II tests minimality against the support of the integer vector.
Real inclusion does not change that support. -/
theorem kernel_circuit (hq : Circuits.Circuit (Circuits.null T) q) :
    GroupConstrainedIP.Circuit (kernel T) q := by
  refine ⟨Circuits.realVec_eq_zero.not.mp hq.elementary.ne,
    hq.elementary.mem, hq.primitive, fun y hn hy ↦ ?_⟩
  rw [← Circuits.support_realVec q]
  exact hq.elementary.minimal y hy hn

theorem full (ht : LinearIndependent ℚ (overQ T).row) : Full Tᵀ := by
  have hp : Cap.Presents T (Cap.rowSpace T) := ⟨ht, rfl⟩
  obtain ⟨K, hk⟩ := hp.exists_ne_zero
  rw [Cap.magnitude_eq_magn] at hk
  exact full_iff.mpr ⟨K, Int.natAbs_ne_zero.mp hk⟩

/-- The adapted basis contains the support except for one index.
Primitivity bounds the omitted coordinate by the basis determinant,
so cancellation is valid even for a non-unimodular basis. -/
theorem evaluation (ht : LinearIndependent ℚ (overQ T).row)
    (hq : Circuits.Circuit (Circuits.null T) q) (w : Fin N → ℤ) :
    ∃ J, (w ⬝ᵥ q).natAbs ≤ magn (prepend Tᵀ w) J := by
  have hf := full ht
  have hc : GroupConstrainedIP.Circuit (kernel Tᵀᵀ) q := kernel_circuit hq
  obtain ⟨K, j, hk, _, hs⟩ := adapted_support hf hc
  have hp : 0 < magn Tᵀ K := Int.natAbs_pos.mpr hk
  have hj : (q j).natAbs ≤ magn Tᵀ K :=
    (Nat.le_mul_of_pos_left _ (content_pos hf)).trans
      (Nat.le_of_dvd hp (scale_divides hk hc hs))
  have he := congrArg Int.natAbs (expand_on_support hk (mem_null.mp hc.2.1) hs w)
  rw [Int.natAbs_mul, Int.natAbs_mul, mul_comm _ (q j).natAbs] at he
  exact ⟨Fin.cons j K, Nat.le_of_mul_le_mul_left
    (he.trans_le (Nat.mul_le_mul_right _ hj)) hp⟩

end GroupOptimization.GeneralDeltaIP.Gain.CircuitGain
