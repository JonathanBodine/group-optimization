import GeneralDeltaChallenges.Rectangle
import GeneralDeltaIP.RoomsRect.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Alternating contacts with the interior and exterior of a rectangle -/

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Rooms

theorem opposite_of : Outside → Sides → Opposite := by
  intro outside sidesLaw E V n a b H P layout x y u v fit
  have edge := (sidesLaw layout fit).2
  have ext := outside layout fit
  obtain ⟨xp,yp,xu,yv,un,vn⟩ := fit
  have sub : middle P x y u v ⊆ rect P x y u v := by
    rintro z ⟨i,j,hi,iu,hj,jv,hz⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega,hz⟩
  have beyond (i j) (hi : i ≤ n) (hj : j ≤ n) (off : i < x ∨ u < i) :
      P i j ⊆ outer P n x y u v := by
    intro z hz
    refine ⟨⟨i,j,Nat.zero_le _,hi,Nat.zero_le _,hj,hz⟩,?_⟩
    rintro ⟨r,s,xr,ru,ys,sv,h⟩
    have same := (layout.apart i j r s hi hj (by omega) (by omega) z hz h).1
    omega
  refine ⟨(rectangular layout (x+1) (y+1) (u-1) (v-1)
    (by omega) (by omega) (by omega) (by omega)).2,ext,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ h g ↦ g.2 (sub h)
  · rw [edge]
    exact Set.disjoint_left.mpr fun _ h g ↦ g.2 h
  · rw [edge]
    exact Set.disjoint_left.mpr fun _ h g ↦ h.2 g.1
  · obtain ⟨s,hs,t,ht,adj⟩ := layout.along (x+1) y (by omega) (by omega)
    exact ⟨t,⟨x+1,y+1,le_rfl,by omega,le_rfl,by omega,ht⟩,
      s,⟨x+1,y,by omega,by omega,le_rfl,le_rfl,hs⟩,adj.flip⟩
  · obtain ⟨s,hs,t,ht,adj⟩ := layout.across u (y+1) un (by omega)
    exact ⟨t,beyond (u+1) (y+1) (by omega) (by omega) (by omega) ht,
      s,⟨u,y+1,le_rfl,le_rfl,le_rfl,by omega,hs⟩,adj.flip⟩
  · obtain ⟨s,hs,t,ht,adj⟩ := layout.along (x+1) (v-1) (by omega) (by omega)
    rw [show v-1+1 = v by omega] at ht
    exact ⟨s,⟨x+1,v-1,le_rfl,by omega,by omega,le_rfl,hs⟩,
      t,⟨x+1,v,by omega,by omega,le_rfl,le_rfl,ht⟩,adj⟩
  obtain ⟨s,hs,t,ht,adj⟩ := layout.across (x-1) (y+1) (by omega) (by omega)
  rw [show x-1+1 = x by omega] at ht
  exact ⟨s,beyond (x-1) (y+1) (by omega) (by omega) (by omega) hs,
    t,⟨x,y+1,le_rfl,le_rfl,le_rfl,by omega,ht⟩,adj⟩

end GroupOptimization.GeneralDeltaIP.Rectangle
