import GeneralDeltaIP.SignLiftUnit.Results
import GeneralDeltaIP.SignLiftSupport.Results
import GeneralDeltaIP.SignLiftStars.Results
import GeneralDeltaIP.RationalWallSigns.Results
import GeneralDeltaIP.RationalWallComplete.Results

/-! # Lifting a binary graph on the same labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F I : Type} {a z : E → V} {L : Submodule ℚ (E → ℚ)}

open RationalWall

private def sideSign (x : ℚ) : ℚ := if x < 0 then -1 else 1

private theorem sideSign_mul (x a : ℚ) (nz : x ≠ 0) (unit : a = 1 ∨ a = -1) :
    sideSign (a * x) = a * sideSign x := by
  rcases unit with rfl|rfl
  · simp
  rcases lt_or_gt_of_ne nz with h|h
  · simp [sideSign,h,not_lt_of_ge h.le]
  simp [sideSign,h,not_lt_of_ge h.le]

private theorem in_range (W : (V → ℚ) →ₗ[ℚ] (E → ℚ))
    (pair : unitPair a z W) (c : V → ℚ) (hc : c ∈ LinearMap.ker W) (nz : ∀ v, c v ≠ 0) :
    ∃ s, (tension ℚ a z).map (turn s) ≤ LinearMap.range W := by
  choose α β hα hβ coeff using pair
  let s : E → Bool := fun e ↦ decide (α e * sideSign (c (z e)) = -1)
  refine ⟨s,?_⟩
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  refine ⟨fun v ↦ sideSign (c v) * u v,?_⟩
  funext e
  have agree : α e * sideSign (c (z e)) = β e * sideSign (c (a e)) := by
    rw [← sideSign_mul _ _ (nz _) (hα e),← sideSign_mul _ _ (nz _) (hβ e)]
    apply congrArg
    rw [← sub_eq_zero,← coeff,LinearMap.mem_ker.mp hc]
    rfl
  have mask : α e * sideSign (c (z e)) = if s e then (-1 : ℚ) else 1 := by
    simp only [s,decide_eq_true_eq]
    unfold sideSign
    rcases hα e with h|h <;> rw [h] <;> split <;> norm_num
  rw [coeff,← mul_assoc,← mul_assoc,← agree,mask,← mul_sub]
  change (if s e then (-1 : ℚ) else 1) * (u (z e) - u (a e)) =
    if s e then -(u (z e) - u (a e)) else u (z e) - u (a e)
  split <;> simp

theorem graphic : Graphic := by
  intro E V _ _ a z L cap bin
  obtain ⟨W,pair,sub⟩ := stars a z L (by rw [← bin]; exact unitLift L cap)
  have eq : finrank ℚ L = finrank ℚ (tension ℚ a z) := by
    rw [← finrank_modTwo L,bin,← tensionReduction a z,finrank_modTwo]
  obtain ⟨c,hc,nz⟩ := fullSupport a z W pair ((Submodule.finrank_mono sub).trans_eq eq)
  obtain ⟨s,le⟩ := in_range W pair c hc nz
  refine ⟨s,(Submodule.eq_of_le_of_finrank_eq (le.trans sub) ?_).symm⟩
  rw [← finrank_modTwo,(reorient s _).2,finrank_modTwo,eq]

end GroupOptimization.GeneralDeltaIP.SignLift
