import GeneralDeltaChallenges.PathCube
import GeneralDeltaIP.PathCubeSize.Results

/-! # Uniqueness of a nontrivial fiber when adding one coordinate -/

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset

private theorem collision {α β : Type} [DecidableEq α] [DecidableEq β]
    (Z : Finset α) (f : α → β) (bound : Z.card ≤ (Z.image f).card + 1)
    {x y u v : α} (hx : x ∈ Z) (hy : y ∈ Z) (hu : u ∈ Z) (hv : v ∈ Z)
    (xy : x ≠ y) (same : f x = f y) (uv : u ≠ v) (also : f u = f v) :
    f x = f u := by
  by_contra diff
  have ux : u ≠ x := fun h ↦ diff (congrArg f h.symm)
  have yu : y ≠ u := fun h ↦ diff (same.trans (congrArg f h))
  have vx : v ≠ x := fun h ↦ diff ((also.trans (congrArg f h)).symm)
  have cover : Z.image f ⊆ ((Z.erase x).erase u).image f := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    apply mem_image.mpr
    by_cases ax : a = x
    · exact ⟨y,mem_erase.mpr ⟨yu,mem_erase.mpr ⟨xy.symm,hy⟩⟩,
        same.symm.trans (congrArg f ax.symm)⟩
    by_cases au : a = u
    · exact ⟨v,mem_erase.mpr ⟨uv.symm,mem_erase.mpr ⟨vx,hv⟩⟩,
        also.symm.trans (congrArg f au.symm)⟩
    exact ⟨a,mem_erase.mpr ⟨au,mem_erase.mpr ⟨ax,ha⟩⟩,rfl⟩
  have lower := (card_le_card cover).trans card_image_le
  have first := card_erase_add_one hx
  have second := card_erase_add_one (mem_erase.mpr ⟨ux,hu⟩)
  omega

theorem singleFiber : SingleFiber := by
  intro r S X shape B i hi off x hx y hy u hu v hv xy same uv also
  let A := B ∩ S
  let D := insert i A
  let Z := X.image (keep D)
  have sub : A ⊆ S := inter_subset_right
  have small : Shape D Z := project shape D (insert_subset hi sub)
  have base := project shape A sub
  have low := size _ _ ⟨0,base.root⟩ base.steps
  have read (w : Bits r) (hw : w ∈ X) : keep B (keep D w) = keep B w := by
    funext j
    by_cases hj : j ∈ S
    · by_cases h : j ∈ B <;> simp [keep,A,D,h,hj]
    simp [keep,A,D,hj,shape.bounds w hw j hj]
  have cover : X.image (keep A) ⊆ Z.image (keep B) := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨_,mem_image_of_mem _ ha,?_⟩
    rw [read a ha]
    funext j
    by_cases hj : j ∈ S
    · simp [keep,A,hj]
    simp [keep,A,hj,shape.bounds a ha j hj]
  have bound : Z.card ≤ (Z.image (keep B)).card + 1 := by
    have high := small.size
    rw [show D = insert i A from rfl,card_insert_of_notMem
      (show i ∉ A from fun h ↦ off (mem_inter.mp h).1)] at high
    have := card_le_card cover
    omega
  have ne {p q : Bits r} (h : p i ≠ q i) : keep D p ≠ keep D q := by
    intro eq
    exact h (by simpa [keep,D] using congrFun eq i)
  rw [← read x hx,← read u hu]
  refine collision Z (keep B) bound (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) (ne xy) ?_ (ne uv) ?_
  · rw [read x hx,read y hy,same]
  rw [read u hu,read v hv,also]

end GroupOptimization.GeneralDeltaIP.PathCube
