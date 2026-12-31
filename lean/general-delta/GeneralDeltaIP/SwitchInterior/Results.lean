import GeneralDeltaChallenges.SwitchInterior
import GeneralDeltaIP.SwitchFrames.Results
import GeneralDeltaIP.SwitchToggle.Results

/-! # Bounding rows distinguished on two disjoint parts of a movable set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Function Relations
open scoped Classical

theorem selection : Selection := by
  intro R _
  obtain ⟨n,extract⟩ := twoLists (R := R)
  refine ⟨n,?_⟩
  rintro I V _ A S big ⟨X,Y,sx,sy,apart,ix,iy⟩
  obtain ⟨a,x,y,ia,hx,hy⟩ := extract (restrictions A X) (restrictions A Y) big ix iy
  let l : R × Bool → V := Subtype.val ∘ x
  let r : R × Bool → V := Subtype.val ∘ y
  have il : Injective l := Subtype.val_injective.comp hx.1
  have ir : Injective r := Subtype.val_injective.comp hy.1
  have ne (i j) : l i ≠ r j := by
    intro eq
    have mem : l i ∈ Y := eq.symm ▸ (show r j ∈ Y from (y j).property)
    exact Set.disjoint_left.mp apart (x i).property mem
  refine ⟨a,l,r,ia,⟨il,hx.2⟩,⟨ir,hy.2⟩,?_,?_⟩
  · rintro ⟨(i|i),b⟩ ⟨(j|j),c⟩ h
    · exact congrArg (Prod.map (Sum.inl : R → R ⊕ R) id) (il (a₁ := (i,b)) (a₂ := (j,c)) h)
    · exact (ne (i,b) (j,c) h).elim
    · exact (ne (j,c) (i,b) h.symm).elim
    · exact congrArg (Prod.map (Sum.inr : R → R ⊕ R) id) (ir (a₁ := (i,b)) (a₂ := (j,c)) h)
  rintro _ ⟨⟨(i|i),b⟩,rfl⟩
  · exact sx (x (i,b)).property
  · exact sy (y (i,b)).property

theorem interiorBound : InteriorBound := by
  intro m
  obtain ⟨p,q,get⟩ := force m
  obtain ⟨n,extract⟩ := selection (R := Rect p q)
  refine ⟨Fintype.card (Ends p q × Bool) + Fintype.card (Axis p q),n,?_⟩
  intro E V I _ _ _ a z A S even mobile exclude rich
  by_contra! big
  obtain ⟨f,x,y,inj,hx,hy,ib,sub⟩ := extract A S big.le rich
  have move := mobile le_rfl (both x y) (branch p q ∘ Prod.fst) ib sub
  have free := toFrame p q a z (A ∘ f) x y (fun i ↦ even (f i)) hx hy ib move
  exact exclude ((rowMinor a z A f inj).trans (get _ free))

end GroupOptimization.GeneralDeltaIP.Switch
