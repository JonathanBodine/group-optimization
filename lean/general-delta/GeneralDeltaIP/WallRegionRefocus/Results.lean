import GeneralDeltaChallenges.WallRegionJoins
import GeneralDeltaIP.WallRegionAlignment.Results

/-! # A minimal whole mask containing a coherent set of labels -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Relations

private theorem compose_mask {E : Type} {U : Space E} {D S T : Set E}
    (outer : Mask U D S) (inner : Mask U S T) : Mask U D (S ∩ T) := by
  intro x hx
  obtain ⟨y,hy,read⟩ := inner x hx
  obtain ⟨z,hz,out⟩ := outer y hy
  refine ⟨z,hz,fun i hi ↦ ?_⟩
  rw [out i hi]
  by_cases mem : i ∈ S
  · by_cases h : i ∈ T <;> simp [mem,h,read i mem]
  simp [mem]

theorem refocus : Refocus := by
  intro E C _ U t X Y joined
  let family := {Z : Set C | Y ⊆ Z ∧ Z ⊆ X ∧ Mask U (t ⁻¹' X) (t ⁻¹' Z)}
  have self : X ∈ family :=
    ⟨joined.1,Set.Subset.rfl,fun x hx ↦ ⟨x,hx,fun _ hi ↦ (Set.indicator_of_mem hi x).symm⟩⟩
  obtain ⟨Z,⟨sub,inside,outer⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite
    ⟨X,self⟩
  have force (W : Set C) (mask : Mask U (t ⁻¹' Z) (t ⁻¹' W)) (inc : Y ⊆ W) : Z ⊆ W := by
    have small : Z ∩ W ∈ family :=
      ⟨Set.subset_inter sub inc,Set.inter_subset_left.trans inside,compose_mask outer mask⟩
    have eq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (least _ small)
    exact eq.symm.subset.trans Set.inter_subset_right
  refine ⟨Z,sub,inside,Set.Subset.rfl,?_⟩
  intro W mask
  rcases joined.2 (Z ∩ W) (compose_mask outer mask) with yes|no
  · exact .inl (force W mask (yes.trans Set.inter_subset_right))
  exact .inr (force Wᶜ mask.compl (fun _ h hw ↦ no h ⟨sub h,hw⟩))

theorem coherent : Coherent := by
  intro E C U t X A together
  refine ⟨Set.image_subset_iff.mpr together.1,?_⟩
  intro Z mask
  rcases together.2 _ mask with left|right
  · exact .inl (Set.image_subset_iff.mpr left)
  exact .inr (Set.image_subset_iff.mpr right)

end GroupOptimization.GeneralDeltaIP.WallRegion
