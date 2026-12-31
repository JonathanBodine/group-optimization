import GeneralDeltaChallenges.Rectangle
import GeneralDeltaIP.RoomsRect.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # The four disjoint sides of a rectangular frame -/

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Rooms WallGraph

variable {E V : Type} {a b : E → V} {H : Set E} {P : ℕ → ℕ → Set V}
  {n x y u v : ℕ}

private theorem classify (fit : Fits n x y u v) (s : Fin 4) {w : V}
    (h : w ∈ sides P x y u v s) :
    ∃ i j, x ≤ i ∧ i ≤ u ∧ y ≤ j ∧ j ≤ v ∧ w ∈ P i j ∧
      ¬ (x < i ∧ i < u ∧ y < j ∧ j < v) ∧
      s = (if j = y then 0 else if j = v then 2 else if i = u then 1 else 3) := by
  unfold Fits at fit
  fin_cases s <;> simp [sides] at h <;>
    obtain ⟨i,j,_,_,_,_,hit⟩ := h <;>
    refine ⟨i,j,?_,?_,?_,?_,hit,?_,?_⟩ <;> (first | omega | split_ifs <;> first | rfl | omega)

private theorem contacts (layout : Layout a b H P n) (fit : Fits n x y u v) (s : Fin 4) :
    touch a b H (sides P x y u v s) (sides P x y u v (finRotate 4 s)) := by
  unfold Fits at fit
  have next (i : ℕ) (le : i ≤ n) : touch a b H (P i (v-1)) (P i v) := by
    have h := layout.along i (v-1)
    rw [show v-1+1 = v by omega] at h
    exact h le (by omega)
  fin_cases s
  · obtain ⟨p,hp,q,hq,edge⟩ := layout.along u y (by omega) (by omega)
    refine ⟨p,⟨u,y,?_,?_,?_,?_,hp⟩,q,⟨u,y+1,?_,?_,?_,?_,hq⟩,edge⟩ <;> omega
  · obtain ⟨p,hp,q,hq,edge⟩ := next u (by omega)
    refine ⟨p,⟨u,v-1,?_,?_,?_,?_,hp⟩,q,⟨u,v,?_,?_,?_,?_,hq⟩,edge⟩ <;> omega
  · obtain ⟨p,hp,q,hq,edge⟩ := next x (by omega)
    refine ⟨q,⟨x,v,?_,?_,?_,?_,hq⟩,p,⟨x,v-1,?_,?_,?_,?_,hp⟩,edge.flip⟩ <;> omega
  obtain ⟨p,hp,q,hq,edge⟩ := layout.along x y (by omega) (by omega)
  refine ⟨q,⟨x,y+1,?_,?_,?_,?_,hq⟩,p,⟨x,y,?_,?_,?_,?_,hp⟩,edge.flip⟩ <;> omega

theorem sides_ok : Sides := by
  intro E V n a b H P layout x y u v fit
  refine ⟨⟨?_,?_,contacts layout fit⟩,Set.Subset.antisymm ?_ ?_⟩
  · intro s t ne
    apply Set.disjoint_left.mpr
    intro w hs ht
    obtain ⟨i,j,_,_,_,_,hw,_,es⟩ := classify fit s hs
    obtain ⟨k,l,_,_,_,_,gw,_,et⟩ := classify fit t ht
    unfold Fits at fit
    obtain ⟨rfl,rfl⟩ := layout.apart i j k l (by omega) (by omega) (by omega) (by omega) w hw gw
    exact ne (es.trans et.symm)
  · intro s
    unfold Fits at fit
    fin_cases s <;> simp [sides] <;>
      exact (rectangular layout _ _ _ _ (by omega) (by omega) (by omega) (by omega)).2
  · intro w hw
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hw
    obtain ⟨i,j,xi,iu,yj,jv,h,off,_⟩ := classify fit s hs
    refine ⟨⟨i,j,xi,iu,yj,jv,h⟩,?_⟩
    rintro ⟨k,l,_,_,_,_,g⟩
    unfold Fits at fit
    have := layout.apart i j k l (by omega) (by omega) (by omega) (by omega) w h g
    omega
  rintro w ⟨⟨i,j,xi,iu,yj,jv,h⟩,off⟩
  unfold Fits at fit
  apply Set.mem_iUnion.mpr
  by_cases top : j = y
  · exact ⟨0,i,j,xi,iu,yj,top.le,h⟩
  by_cases bottom : j = v
  · exact ⟨2,i,j,xi,iu,bottom.ge,jv,h⟩
  by_cases right : i = u
  · exact ⟨1,i,j,right.ge,iu,by omega,by omega,h⟩
  by_cases left : i = x
  · exact ⟨3,i,j,xi,left.le,by omega,by omega,h⟩
  exact (off ⟨i,j,by omega,by omega,by omega,by omega,h⟩).elim

end GroupOptimization.GeneralDeltaIP.Rectangle
