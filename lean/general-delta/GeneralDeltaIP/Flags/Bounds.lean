import GeneralDeltaChallenges.FlagReduction
import GeneralDeltaIP.Flags.Counting
import GeneralDeltaIP.Triangular.Flag
import GeneralDeltaIP.Triangular.Bounds

/-! # The flag bound, its cap estimate, and the sufficient binary hypothesis -/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation GroupOptimization.GeneralDeltaIP.Flag Triangular

/-- First discard the regular layers, then use triangular descent. -/
theorem flagBound : FlagBound :=
  fun U ↦ bound_of_chains U (nonregular_chain_le U) _ (nonregularity_mem U)

theorem cappedFlags : CappedFlags := by
  intro ι _ D L hL
  constructor
  · exact (flagBound _).trans (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (tau_modTwo_le_log hL))) _)
  rw [pow_succ,mul_comm]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hL.pos.ne')) _

/-- Uniform control of the two inputs to a comparison argument also holds
on every binary minor, without resaturating after each operation. -/
theorem minor_flags_of_cap {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : Submodule ℚ (ι → ℚ)} {V : Submodule (ZMod 2) (κ → ZMod 2)}
    {D : ℕ} (hc : Cap.AtMost L D) (h : Minor (modTwo L) V) :
    tau V ≤ Nat.log 2 D ∧ nonregularity V ≤ 2 ^ (Nat.log 2 D + 1) - 2 := by
  have ht := (tau_minor_le h).trans (tau_modTwo_le_log hc)
  exact ⟨ht,(flagBound V).trans (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ht)) _)⟩

theorem boundedDistanceAt_of_flags {D k a : ℕ} (h : FlagDistance k a)
    (hk : 2 ^ (Nat.log 2 D + 1) - 2 ≤ k) : BoundedDistanceAt D :=
  ⟨a,fun L hL ↦ h _ ((cappedFlags D L hL).1.trans hk)⟩

theorem flagReduction : FlagReduction := by
  intro h D _
  obtain ⟨_,hb⟩ := h (2 ^ (Nat.log 2 D + 1) - 2)
  exact boundedDistanceAt_of_flags hb le_rfl

theorem cap_three_of_two_layers {a : ℕ} (h : FlagDistance 2 a) : BoundedDistanceAt 3 :=
  boundedDistanceAt_of_flags h (by decide)

end GroupOptimization.GeneralDeltaIP
