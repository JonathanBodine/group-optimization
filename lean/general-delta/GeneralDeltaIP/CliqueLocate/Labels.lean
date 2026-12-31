import GeneralDeltaChallenges.CliqueDisplay
import GeneralDeltaIP.GroupCopies.Basic

/-! # Recording the positions and pins of a coordinate minor

Projection restricts the current injection. A section also pins all
discarded coordinates at their original positions.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary Block Replication Function Relations Wing

namespace Location

variable {E J : Type} {U : Space E} {V : Space J}

theorem labels (h : Minor U V) :
    ∃ (f : J → E) (P : Set E), Injective f ∧ Disjoint (Set.range f) P ∧
      copies (center U P) f = V := by
  induction h with
  | refl =>
    refine ⟨id,∅,injective_id,Set.disjoint_empty _,?_⟩
    rw [copies_id]
    ext x
    simp [mem_center_iff]
  | project _ S ih =>
    obtain ⟨f,P,inj,dis,rfl⟩ := ih
    refine ⟨f ∘ (Subtype.val : S → _),P,inj.comp Subtype.val_injective,
      dis.mono_left (Set.range_comp_subset_range ..),?_⟩
    rw [← copies_comp]
    rfl
  | @sectionSpace J V _ S ih =>
    obtain ⟨f,P,inj,dis,rfl⟩ := ih
    refine ⟨f ∘ (Subtype.val : S → _),P ∪ f '' Sᶜ,inj.comp Subtype.val_injective,
      Set.disjoint_left.mpr ?_,?_⟩
    · rintro _ ⟨i,rfl⟩ (hit|⟨j,hj,eq⟩)
      · exact Set.disjoint_left.mp dis ⟨i.val,rfl⟩ hit
      exact hj (inj eq ▸ i.property)
    have pins : center U (P ∪ f '' Sᶜ) = center (center U P) (f '' Sᶜ) := by
      ext x
      simp only [mem_center_iff,Set.forall_mem_union,and_assoc]
    rw [pins,← copies_comp,← Duplicate.center_read]
    rfl

end Location

theorem locate : Locate := by
  rintro E _ U n ⟨J,V,h,e,eq⟩
  obtain ⟨f,P,inj,dis,rfl⟩ := Location.labels h
  exact ⟨f ∘ e,P,inj.comp e.injective,dis.mono_left (Set.range_comp_subset_range ..),
    (copies_comp _ f e).symm.trans eq⟩

end GroupOptimization.GeneralDeltaIP.Clique
