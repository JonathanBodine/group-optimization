import GeneralDeltaChallenges.PathCube

/-! # Counting the vertices lost when forgetting labelled axes -/

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset
open scoped Classical

variable {r : ℕ} {S T B : Finset (Fin r)} {X : Finset (Bits r)}

private theorem projected_axes (h : axes S X) (sub : T ⊆ S) (kept : T ⊆ B) :
    axes T (X.image (keep B)) := by
  intro i hi
  obtain ⟨x,hx,y,hy,eq⟩ := h i (sub hi)
  refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
  funext j
  by_cases hj : j ∈ B
  · simpa only [Pi.sub_apply,keep,ite_eq_left hj] using congrFun eq j
  have ne : j ≠ i := fun e ↦ hj (e.symm ▸ kept hi)
  simp [keep,oneBit,hj,ne]

private theorem lost {i : Fin r} (edge : link X (oneBit i)) (off : i ∉ B) :
    (X.image (keep B)).card < X.card := by
  obtain ⟨x,hx,y,hy,eq⟩ := edge
  have same : keep B y = keep B x := by
    funext j
    by_cases hj : j ∈ B
    · have ne : j ≠ i := fun e ↦ off (e ▸ hj)
      have he : y j - x j = 0 := by simpa [oneBit,ne] using congrFun eq j
      simp [keep,hj,sub_eq_zero.mp he]
    simp [keep,hj]
  apply lt_of_le_of_ne card_image_le
  intro he
  have id := card_image_iff.mp he hy hx same
  have := congrFun eq i
  simp [id,oneBit] at this

private theorem losses (h : axes T X) (dis : Disjoint T B) :
    (X.image (keep B)).card + T.card ≤ X.card := by
  induction T using Finset.induction_on generalizing X with
  | empty => simpa using (card_image_le (s := X) (f := keep B))
  | @insert i T hi ih =>
    have out : i ∉ B := disjoint_left.mp dis (mem_insert_self _ _)
    have rest : Disjoint T B := disjoint_left.mpr fun _ ht ↦
      disjoint_left.mp dis (mem_insert_of_mem ht)
    have drop := lost (B := T ∪ B) (h i (mem_insert_self _ _))
      (fun e ↦ (mem_union.mp e).elim hi out)
    have bound := ih (projected_axes h (subset_insert _ _) (subset_union_left (s₂ := B))) rest
    have comp : keep B ∘ keep (T ∪ B) = keep B := by
      funext x j
      by_cases hj : j ∈ B <;> simp [keep,hj]
    rw [image_image,comp] at bound
    rw [card_insert_of_notMem hi]
    omega

theorem size : Size := by
  intro r S X ne h
  have lower := losses h (B := ∅) (by simp)
  have pos := card_pos.mpr (ne.image (keep ∅))
  omega

theorem project : Project := by
  intro r S X h B sub
  refine ⟨mem_image.mpr ⟨0,h.root,?_⟩,?_,projected_axes h.steps sub (Subset.refl _),?_⟩
  · funext j
    simp [keep]
  · intro x hx i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    simp [keep,hi]
  have rem : axes (S \ B) X := fun i hi ↦ h.steps i (mem_sdiff.mp hi).1
  have drop := losses rem (B := B) (disjoint_left.mpr fun _ hi ↦ (mem_sdiff.mp hi).2)
  have := card_sdiff_add_card_eq_card sub
  have := h.size
  omega

end GroupOptimization.GeneralDeltaIP.PathCube
