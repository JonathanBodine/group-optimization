import GeneralDeltaChallenges.PartPinning
import GeneralDeltaIP.PinLift.Bounds
import GeneralDeltaIP.PinLift.Divide
import GeneralDeltaIP.AllGains.Results

/-!
# Small lifts for any presentation of a TU kernel

Only the equation space must have cap one. After dividing by a
factorial and taking an integral preimage, pass to the TU basis for
rounding. The resulting word solves the original equations.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

variable {N h r a d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem eq_rank_le (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ) :
    finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ≤ r := by
  have hw : finrank ℚ ↥(rowSpace W) ≤ r := by
    rw [rowSpace, ← rank_eq_finrank_span_row]
    exact (rank_le_card_height _).trans (Fintype.card_fin _).le
  have := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace T) (rowSpace W)
  omega

theorem regularLift : RegularLift := by
  intro a d hd
  obtain ⟨ε,L,hε,hL,solve⟩ := generalLift a _ (roundCap_pos a hd)
  refine ⟨ε,L*d.factorial,hε,Nat.mul_pos hL (Nat.factorial_pos d),?_⟩
  intro N h r T W rank s fits x p box ht hw
  obtain ⟨t,U,_,hu,tu,_⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (L := rowSpace T) (rho_le_iff.mp fits)
  obtain ⟨z,_,zt,zw⟩ := s.divide hL (F := univ) (by simp [On]) ht hw
  have uz := int_combined_kernel_mono (hu.2.le.trans
    (show rowSpace T ≤ rowSpace T ⊔ rowSpace T from le_sup_left)) zt zt
  have eq : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z) := by
    rw [hw,zw,Nat.cast_mul,mul_smul]
    ext
    simp [realGain]
  obtain ⟨y,hy,yt,yw⟩ := Rounds.transfer (d := d) (a := a) solve tu
    (by rw [hu.2]; exact s.joint_cap) ((eq_rank_le U W).trans rank) x z box
    (real_kernel_mono hu.2.le ht) uz eq
  have ty := int_combined_kernel_mono (hu.2.ge.trans
    (show rowSpace U ≤ rowSpace U ⊔ rowSpace U from le_sup_left)) yt yt
  exact ⟨y,hy,ty,by rw [yw,zw,Nat.cast_mul,mul_smul]⟩

end GroupOptimization.GeneralDeltaIP.Gain
