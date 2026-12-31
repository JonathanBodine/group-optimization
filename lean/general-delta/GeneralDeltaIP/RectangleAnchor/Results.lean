import GeneralDeltaChallenges.RectangleAnchor
import GeneralDeltaIP.RuralFork.Results

/-! # First contacts and translated layouts -/

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Rooms WallGraph

theorem first : First := by
  rintro E V a b H B Z A feeds dis sub ⟨x,hx⟩
  obtain ⟨D,_,tied,xd,y,yd,yb⟩ := feeds x (sub hx)
  have back : Rural.Feeds a b H D A := fun z hz ↦ ⟨D,le_rfl,tied,hz,x,xd,hx⟩
  have single : Tied a b H {y} := by
    rintro _ _ _ rfl _ rfl
    rfl
  have off : Disjoint {y} A := Set.disjoint_singleton_left.mpr (Set.disjoint_right.mp dis yb)
  have no : ¬ Rural.reaches a b H (D \ A) {y} A := by
    rintro ⟨_,_,within,_,z,hz,za⟩
    exact (within hz).2 za
  obtain ⟨S,ys,small,conn,hit⟩ := Rural.firstHit a b H D A {y} A back
    (Set.singleton_subset_iff.mpr yd) (Set.singleton_nonempty _) single off no
  exact ⟨S,conn,⟨y,ys (Set.mem_singleton _),yb⟩,
    Set.disjoint_left.mpr fun _ h ↦ (small h).2,hit⟩

theorem move : Move := by
  intro E V n a b H P layout x y k xk yk
  constructor
  · refine ⟨fun i j hi hj ↦ layout.live (x+i) (y+j) (by omega) (by omega),
      fun i j hi hj ↦ layout.tied (x+i) (y+j) (by omega) (by omega),?_,?_,?_⟩
    · intro i j s t hi hj hs ht w hw hw'
      obtain ⟨eq,eq'⟩ := layout.apart (x+i) (y+j) (x+s) (y+t)
        (by omega) (by omega) (by omega) (by omega) w hw hw'
      exact ⟨Nat.add_left_cancel eq,Nat.add_left_cancel eq'⟩
    · intro i j hi hj
      exact layout.across (x+i) (y+j) (by omega) (by omega)
    intro i j hi hj
    exact layout.along (x+i) (y+j) (by omega) (by omega)
  ext w
  constructor
  · rintro ⟨i,j,_,hi,_,hj,hw⟩
    exact ⟨x+i,y+j,by omega,by omega,by omega,by omega,hw⟩
  rintro ⟨i,j,xi,ik,yj,jk,hw⟩
  refine ⟨i-x,j-y,by omega,by omega,by omega,by omega,?_⟩
  rwa [shift,Nat.add_sub_of_le xi,Nat.add_sub_of_le yj]

end GroupOptimization.GeneralDeltaIP.Rectangle
