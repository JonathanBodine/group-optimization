import GeneralDeltaChallenges.LiftGridStart
import GeneralDeltaIP.RoomsPrepare.Results
import GeneralDeltaIP.FacesRetained.Results
import GeneralDeltaIP.RectangleLocate.Results

/-! # Locating a subarray simultaneously in the original and retained graphs -/

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open Rooms Rectangle WallGraph

theorem shrink : Shrink := by
  intro E V G o p L Z P n rim pair x k bound
  obtain ⟨old,eq⟩ := Rectangle.move pair.old x 0 k bound (by omega)
  have sub : area (shift P x 0) k ⊆ area P n := by
    rw [eq]
    rintro v ⟨i,j,_,_,_,_,h⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega,h⟩
  exact ⟨⟨rim.low,rim.rim,rim.off.mono_right sub,rim.corners,rim.tied⟩,
    old,sub.trans pair.inside,pair.dis.mono_left sub,
    (Rectangle.move pair.new x 0 k bound (by omega)).1⟩

theorem start_of : RimArray → Start := by
  intro rimArray E V _ G o h p W Z data core n large
  have bound : 2*(2*n+2)+4 ≤ h := by omega
  obtain ⟨L,rim⟩ := rimArray data (2*n+2) bound
  have pair := prepare data core (2*n+2) bound
  obtain ⟨F,fin,live,c,d,q,disk⟩ := (Faces.realize data core).1
  have ends : vertices Prod.fst Prod.snd (roads G o Z) ⊆ Z := by
    rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact he.1
    exact he.2.1
  let P := double (raw W)
  have sub : area (view P Z) (2*n+2) ⊆ area P (2*n+2) ∩ Z := by
    rintro w ⟨i,j,l,r,t,b,hw,hz⟩
    exact ⟨⟨i,j,l,r,t,b,hw⟩,hz⟩
  have dis := rim.off.symm.mono (sub.trans Set.inter_subset_left) rim.corners
  obtain ⟨x,hx,tab⟩ := locate (m := 3) (k := n) pair.new ends (feed core.four)
    (sub.trans Set.inter_subset_right) dis disk le_rfl
  obtain ⟨small,both⟩ := shrink rim pair x n hx
  exact ⟨F,fin,live,L,c,d,q,shift P x 0,small,core,both,tab⟩

end GroupOptimization.GeneralDeltaIP.LiftGrid
