import GeneralDeltaChallenges.ReadoutFlags
import GeneralDeltaIP.DeviceGrade.Results
import GeneralDeltaIP.FlagChain.Results

/-! # Restricting flag counts along arbitrary coordinate readings -/

namespace GroupOptimization.GeneralDeltaIP.Readout

open Relations Binary Block Replication
open GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

private theorem copyGrade {E M : Type} [Fintype E] [Fintype M] (U : Space E)
    (P : Set E) (i : M → E) (A B : Set M)
    (reg : Regular (grade U (P ∪ i '' A) (P ∪ i '' B))) :
    Regular (grade (copies (center U P) i) A B) := by
  let f := (Device.keep B).comp (read (ZMod 2) i)
  have keep (x : Bits E) :
      f (Device.keep (P ∪ i '' B) x) = Device.keep B (read (ZMod 2) i x) := by
    funext j
    change B.indicator ((P ∪ i '' B).indicator x ∘ i) j = B.indicator (x ∘ i) j
    by_cases hj : j ∈ B
    · have mem : i j ∈ P ∪ i '' B := .inr ⟨j,hj,rfl⟩
      simp [hj, mem]
    · simp [hj]
  have eq : Device.padded (copies (center U P) i) A B =
      (Device.padded U (P ∪ i '' A) (P ∪ i '' B)).map f := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨⟨x,hx,rfl⟩,zero⟩ := Wing.mem_center_iff.mp hz
      obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hx
      refine ⟨_,⟨x,Wing.mem_center_iff.mpr ⟨mem,?_⟩,rfl⟩,keep x⟩
      rintro e (he | ⟨j,hj,rfl⟩)
      · exact pin e he
      · exact zero j hj
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hx
      refine ⟨_,Wing.mem_center_iff.mpr ⟨⟨x,?_,rfl⟩,?_⟩,(keep x).symm⟩
      · exact Wing.mem_center_iff.mpr ⟨mem,fun e he ↦ pin e (.inl he)⟩
      · exact fun j hj ↦ pin _ (.inr ⟨j,hj,rfl⟩)
  rw [← Device.paddedGrade, eq]
  apply Device.copyBits _ _ ((Device.paddedGrade _ _ _).mpr reg)
  intro j
  by_cases hj : j ∈ B
  · exact .inr ⟨i j,fun x _ ↦ Set.indicator_of_mem hj (x ∘ i)⟩
  · exact .inl fun x _ ↦ Set.indicator_of_notMem hj (x ∘ i)

theorem copyFlags : CopyFlags := by
  intro E M _ _ U P i
  obtain ⟨k,F,_,mono,_,_,count⟩ := nonregularity_mem (copies (center U P) i)
  obtain ⟨G,mg,bad⟩ := chain_of_bad _ mono k
  rw [← count]
  refine chain_le U (fun j ↦ P ∪ i '' G j) _ ?_ ?_
  · exact fun _ _ le ↦ Set.union_subset_union Set.Subset.rfl (Set.image_mono (mg le))
  · exact fun j hj reg ↦ bad j hj (copyGrade U P i _ _ reg)

end GroupOptimization.GeneralDeltaIP.Readout
