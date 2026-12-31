import GeneralDeltaChallenges.SceneryMask
import GeneralDeltaIP.ReadoutCopy.Results
import GeneralDeltaIP.RepairBasics.Results

/-! # Restricting the support of a coordinate sample -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations Replication
open GroupOptimization.GeneralDeltaIP.Flag

private theorem mask_layer {E : Type} (U : Space E) (S A B : Set E) :
    Device.padded (U.map (Device.keep S)) A B = Device.padded U (A ∩ S) (B ∩ S) := by
  have eq (x : Bits E) : Device.keep B (Device.keep S x) = Device.keep (B ∩ S) x := by
    funext i
    change B.indicator (S.indicator x) i = (B ∩ S).indicator x i
    by_cases hb : i ∈ B <;> by_cases hs : i ∈ S <;> simp [hb,hs]
  ext y
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,pin⟩ := Wing.mem_center_iff.mp h
    refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,(eq x).symm⟩
    rintro i ⟨ha,hs⟩
    exact (Set.indicator_of_mem hs x).symm.trans (pin i ha)
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hx
    refine ⟨_,Wing.mem_center_iff.mpr ⟨⟨x,mem,rfl⟩,?_⟩,eq x⟩
    intro i ha
    by_cases hs : i ∈ S
    · exact (Set.indicator_of_mem hs x).trans (pin i ⟨ha,hs⟩)
    · exact Set.indicator_of_notMem hs x

theorem mask : Mask := by
  intro E _ U S
  obtain ⟨k,F,_,mono,_,_,count⟩ := nonregularity_mem (U.map (Device.keep S))
  obtain ⟨G,mg,bad⟩ := chain_of_bad _ mono k
  rw [← count]
  refine chain_le U (fun j ↦ G j ∩ S) _ ?_ ?_
  · exact fun _ _ le ↦ Set.inter_subset_inter (mg le) Set.Subset.rfl
  · intro j hj reg
    apply bad j hj
    rw [← Device.paddedGrade, mask_layer, Device.paddedGrade]
    exact reg

theorem sample : Sample := by
  intro E F _ _ U S u
  exact (mask (copies U u) S).trans (by
    simpa only [PairRepair.cut_empty] using Readout.copyFlags U ∅ u)

end GroupOptimization.GeneralDeltaIP.Scenery
