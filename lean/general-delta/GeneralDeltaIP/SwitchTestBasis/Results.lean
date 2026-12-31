import GeneralDeltaChallenges.SwitchReady

/-! # Bounding a common basis on separated lists of marks -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open TableRegion

private theorem as_marks {F V : Type} {A : Set (F ⊕ V)} {S : Set V}
    (sub : A ⊆ Sum.inr '' S) : ∃ X ⊆ S, A = Sum.inr '' X := by
  refine ⟨Sum.inr ⁻¹' A,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,eq⟩ := sub hv
    exact Sum.inr.inj eq ▸ hu
  ext e
  constructor
  · intro he
    obtain ⟨v,_,rfl⟩ := sub he
    exact ⟨v,he,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact hv

theorem basisTest : BasisTest := by
  rintro m h n s obstruction F V W E _ _ _ a z T own ok deep near k
    faithful even excluded ready A B H d ⟨left,right,sep,far⟩ sizeA sizeB basis
  obtain ⟨X,hx,rfl⟩ := as_marks left
  obtain ⟨Y,hy,rfl⟩ := as_marks right
  rw [Set.ncard_image_of_injective _ Sum.inr_injective] at sizeA sizeB
  have dis : Disjoint X Y :=
    Set.disjoint_left.mpr fun v vx vy ↦ Set.disjoint_left.mp sep
      (Set.mem_image_of_mem Sum.inr vx) (Set.mem_image_of_mem Sum.inr vy)
  have apart : Apart own near (X ∪ Y) := by
    rw [← Set.image_union] at far
    exact fun u hu v hv ↦ far u v (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv)
  subst d
  by_contra! large
  exact obstruction a z T X Y H faithful even excluded dis (by rwa [sizeB])
    (ready X Y hx hy dis apart sizeB.symm (by rwa [sizeB]))

end GroupOptimization.GeneralDeltaIP.Switch
