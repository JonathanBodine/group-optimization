import GeneralDeltaChallenges.RoomsFour
import GeneralDeltaIP.RoomsRect.Results

/-! # The four quadrants provide disjoint connected exits to the corners -/

namespace GroupOptimization.GeneralDeltaIP.Rooms

theorem four : Four := by
  intro E V n a b H P layout p corner x y hx hy
  let left : Fin 4 → ℕ := ![0,x+1,x+1,0]
  let right : Fin 4 → ℕ := ![x,n,n,x]
  let top : Fin 4 → ℕ := ![0,0,y+1,y+1]
  let bottom : Fin 4 → ℕ := ![y,y,n,n]
  let D (i : Fin 4) := rect P (left i) (top i) (right i) (bottom i)
  have bounds (i : Fin 4) :
      left i ≤ right i ∧ right i ≤ n ∧ top i ≤ bottom i ∧ bottom i ≤ n := by
    fin_cases i <;> simp [left,right,top,bottom] <;> omega
  refine ⟨D,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro w ⟨u,v,lu,ur,tv,vb,h⟩ ⟨s,t,ls,sr,tt,tb,g⟩
    obtain ⟨rfl,rfl⟩ := layout.apart u v s t (ur.trans (bounds i).2.1)
      (vb.trans (bounds i).2.2.2) (sr.trans (bounds j).2.1) (tb.trans (bounds j).2.2.2) w h g
    fin_cases i <;> fin_cases j <;> simp [left,right,top,bottom] at ne lu ur tv vb ls sr tt tb <;>
      omega
  intro i
  obtain ⟨lr,rn,tb,bn⟩ := bounds i
  refine ⟨?_,(rectangular layout _ _ _ _ lr rn tb bn).2,?_,?_⟩
  · rintro w ⟨u,v,_,ur,_,vb,h⟩
    exact ⟨u,v,Nat.zero_le _,ur.trans rn,Nat.zero_le _,vb.trans bn,h⟩
  · let u := x + cX 1 i
    let v := y + cY 1 i
    have meet : left i ≤ u ∧ u ≤ right i ∧ top i ≤ v ∧ v ≤ bottom i ∧
        x ≤ u ∧ u ≤ x+1 ∧ y ≤ v ∧ v ≤ y+1 := by
      fin_cases i <;> simp [u,v,cX,cY,left,right,top,bottom] <;> omega
    obtain ⟨lu,ur,tv,vb,xu,ux,yv,vy⟩ := meet
    obtain ⟨w,h⟩ := layout.live u v (ur.trans rn) (vb.trans bn)
    exact ⟨w,⟨u,v,lu,ur,tv,vb,h⟩,⟨u,v,xu,ux,yv,vy,h⟩⟩
  refine ⟨cX n i,cY n i,?_,?_,?_,?_,corner i⟩ <;>
    fin_cases i <;> simp [cX,cY,left,right,top,bottom] <;> omega

end GroupOptimization.GeneralDeltaIP.Rooms
