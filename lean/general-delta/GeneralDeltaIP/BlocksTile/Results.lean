import GeneralDeltaChallenges.Blocks
import GeneralDeltaIP.RectangleWindow.Results
import GeneralDeltaIP.RoomsRect.Results

/-! # Attaching contacts inside a rectangle preserves disjointness -/

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Rooms Rectangle LiftGrid

theorem make : Make := by
  intro E V G o L P r w ground x y u v fit width height
  have bounds := fit
  unfold Fits at bounds
  have inner : Fits r (x+1) (y+1) (u-1) (v-1) := by unfold Fits; omega
  obtain ⟨S,contact⟩ := ground.mark inner (by omega) (by omega)
  have sub : middle P x y u v ⊆ rect P x y u v := by
    rintro z ⟨i,j,_,_,_,_,h⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega,h⟩
  have tied := (rectangular ground.layout x y u v (by omega) (by omega) (by omega) (by omega)).2
  obtain ⟨z,hz,hit⟩ := contact.live
  refine ⟨rect P x y u v ∪ S,fit,Set.union_subset ((fit.sub P).trans ground.inside) contact.sub,
    tied.merge contact.tied ⟨z,sub hit,hz⟩,Set.subset_union_left,?_,?_,S,contact,rfl⟩
  · rintro z ⟨h|h,inArea⟩
    · exact h
    apply sub
    by_contra miss
    exact Set.disjoint_left.mp contact.miss h ⟨inArea,miss⟩
  obtain ⟨s,hs,edge⟩ := contact.spoke
  exact ⟨s,Or.inr hs,edge⟩

theorem apart_ok : Apart := by
  intro E V G o L P r w ground x y u v x' y' u' v' B T first second sep
  have off : Disjoint T (rect P x y u v) := by
    apply Set.disjoint_left.mpr
    intro z hz h
    obtain ⟨s,t,_,_,_,_,g⟩ := second.onGrid ⟨hz,first.fits.sub P h⟩
    obtain ⟨i,j,_,_,_,_,f⟩ := h
    have a := first.fits
    have b := second.fits
    unfold Fits at a b
    unfold apart at sep
    have := ground.layout.apart i j s t (by omega) (by omega) (by omega) (by omega) z f g
    omega
  obtain ⟨S,contact,eq⟩ := first.extra
  rw [eq,Set.disjoint_union_left]
  refine ⟨off.symm,Set.disjoint_left.mpr ?_⟩
  intro z hz ht
  have dis : Disjoint (S ∪ T) (border P x y u v) := by
    rw [Set.disjoint_union_left]
    have avoid : border P x y u v ⊆ outer P r (x+1) (y+1) (u-1) (v-1) :=
      fun _ h ↦ ⟨first.fits.sub P h.1,h.2⟩
    exact ⟨contact.miss.mono_right avoid,off.mono_right Set.sdiff_subset⟩
  have bounds := second.fits
  unfold Fits at bounds
  obtain ⟨p,hp⟩ := (rectangular ground.layout x' y' u' v'
    (by omega) (by omega) (by omega) (by omega)).1
  have tp := second.contain hp
  have stop := ground.stop first.fits (S ∪ T) (Set.union_subset contact.sub second.sub)
    (contact.tied.merge second.tied ⟨z,hz,ht⟩) dis
    ⟨p,Or.inr tp,Or.inr ⟨second.fits.sub P hp,Set.disjoint_left.mp off tp⟩⟩
  obtain ⟨q,hq,hit⟩ := contact.live
  exact Set.disjoint_left.mp stop (Or.inl hq) hit

end GroupOptimization.GeneralDeltaIP.Blocks
