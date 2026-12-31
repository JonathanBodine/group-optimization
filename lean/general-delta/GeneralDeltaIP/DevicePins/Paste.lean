import GeneralDeltaChallenges.DeviceFrame
import GeneralDeltaIP.WingCost.Basic

/-! # Combining witnesses from separate blocks -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Block Function Finset
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

variable [Fintype C]

private theorem by_blocks (t : E → C) (x : C → Bits E) :
    (fun e ↦ x (t e) e) = ∑ i, (t ⁻¹' {i}).indicator (x i) := by
  funext e
  rw [Finset.sum_apply,sum_eq_single_of_mem (t e) (mem_univ _)]
  · exact (Set.indicator_of_mem (show e ∈ t ⁻¹' {t e} from rfl) _).symm
  intro i _ ne
  exact Set.indicator_of_notMem (show e ∉ t ⁻¹' {i} from Ne.symm ne) _

/-- Independent choices of a physical word at each block paste to a
single physical word, whose marks are pasted by the same choices. -/
theorem Frame.paste (h : Frame t s Y f) (x : C → Bits E) (hx : ∀ i, x i ∈ Y) :
    (fun e ↦ x (t e) e) ∈ Y ∧ f (fun e ↦ x (t e) e) = fun j ↦ f (x (s j)) j := by
  rw [by_blocks t x,map_sum,by_blocks s (fun i ↦ f (x i))]
  exact ⟨Submodule.sum_mem _ fun i _ ↦ h.blocks {i} _ (hx i),
    sum_congr rfl fun i _ ↦ h.blockMap {i} _ (hx i)⟩

/-- To lift a marked word past physical pins, solve one block at a time. -/
theorem Frame.glue (h : Frame t s Y f) {P : Set E} {z : Bits M}
    (localMatch : ∀ i, ∃ y ∈ Y, (∀ e ∈ P, t e = i → y e = 0) ∧
      Set.EqOn (f y) z (s ⁻¹' {i})) :
    z ∈ (center Y P).map f := by
  choose y mem zero eq using localMatch
  obtain ⟨hy,value⟩ := h.paste y mem
  exact ⟨_,Wing.mem_center_iff.mpr ⟨hy,fun e he ↦ zero _ _ he rfl⟩,
    value.trans (funext fun j ↦ eq (s j) (show j ∈ s ⁻¹' {s j} from rfl))⟩

end GroupOptimization.GeneralDeltaIP.Device
