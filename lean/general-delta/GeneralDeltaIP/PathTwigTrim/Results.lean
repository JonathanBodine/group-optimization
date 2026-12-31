import GeneralDeltaChallenges.PathTwig
import GeneralDeltaIP.PathCubeSize.Results

/-! # Restricting to the original axes and extending over unused axes -/

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset

theorem trim_ok : Trim := by
  intro r d Z shape
  refine ⟨mem_image.mpr ⟨0,shape.root,rfl⟩,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩
  · intro i _
    obtain ⟨x,hx,y,hy,step⟩ := shape.steps (i.castAdd d) (mem_univ _)
    refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
    funext j
    change (y - x) (j.castAdd d) = _
    rw [step]
    simp [oneBit]
  have projected := project shape (old r d) (subset_univ _)
  have same : cut (r := r) (d := d) ∘ keep (old r d) = cut := by
    funext x i
    have hi : i.castAdd d ∈ old r d := mem_image_of_mem _ (mem_univ i)
    simp [cut,keep,hi]
  have bound := card_image_le (s := Z.image (keep (old r d))) (f := cut (r := r) (d := d))
  rw [image_image,same] at bound
  exact (bound.trans projected.size).trans (Nat.add_le_add_right (card_image_le (f := Fin.castAdd d)) 1)

theorem extendAxes : ExtendAxes := by
  intro r S X shape
  let Z := X ∪ (Sᶜ).image oneBit
  have sub : X ⊆ Z := subset_union_left
  refine ⟨Z,⟨sub shape.root,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩,sub⟩
  · intro i _
    by_cases inside : i ∈ S
    · obtain ⟨x,hx,y,hy,step⟩ := shape.steps i inside
      exact ⟨x,sub hx,y,sub hy,step⟩
    exact ⟨0,sub shape.root,oneBit i,mem_union.mpr (.inr
      (mem_image_of_mem _ (mem_compl.mpr inside))),sub_zero _⟩
  refine (card_union_le _ _).trans ((Nat.add_le_add shape.size card_image_le).trans ?_)
  rw [card_univ]
  have := card_add_card_compl S
  omega

end GroupOptimization.GeneralDeltaIP.PathCube
