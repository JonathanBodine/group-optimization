import GeneralDeltaChallenges.RoomsPaired
import GeneralDeltaIP.RoomsRect.Results

/-! # Grouping a layout into disjoint two-by-two rectangles -/

namespace GroupOptimization.GeneralDeltaIP.Rooms

theorem doubled : Double := by
  intro E V n a b H P layout k room
  have blocks (i j) (hi : i ≤ k) (hj : j ≤ k) :=
    rectangular layout (2*i+1) (2*j+1) (2*i+1+1) (2*j+1+1)
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨fun i j hi hj ↦ (blocks i j hi hj).1,fun i j hi hj ↦ (blocks i j hi hj).2,?_,?_,?_⟩
  · rintro i j s t hi hj hs ht w ⟨x,y,l,r,d,u,hw⟩ ⟨v,z,l',r',d',u',hw'⟩
    obtain ⟨ex,ey⟩ := layout.apart x y v z (by omega) (by omega) (by omega) (by omega) w hw hw'
    omega
  · intro i j hi hj
    obtain ⟨s,hs,t,ht,edge⟩ := layout.across (2*i+2) (2*j+1) (by omega) (by omega)
    exact ⟨s,⟨2*i+2,2*j+1,by omega,le_rfl,le_rfl,by omega,hs⟩,
      t,⟨2*i+2+1,2*j+1,by omega,by omega,le_rfl,by omega,ht⟩,edge⟩
  intro i j hi hj
  obtain ⟨s,hs,t,ht,edge⟩ := layout.along (2*i+1) (2*j+2) (by omega) (by omega)
  exact ⟨s,⟨2*i+1,2*j+2,le_rfl,by omega,by omega,le_rfl,hs⟩,
    t,⟨2*i+1,2*j+2+1,le_rfl,by omega,by omega,by omega,ht⟩,edge⟩

end GroupOptimization.GeneralDeltaIP.Rooms
