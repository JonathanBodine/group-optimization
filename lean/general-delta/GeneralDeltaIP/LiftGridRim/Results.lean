import GeneralDeltaChallenges.LiftGridStart
import GeneralDeltaIP.RoomsPrepare.Basic
import GeneralDeltaIP.RectangleOutside.Results
import GeneralDeltaIP.TrackWall.Results

/-! # The outer layer of raw cells surrounds the doubled array -/

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open WallGraph Rooms Rectangle Tracks

theorem rimArray : RimArray := by
  intro E V G o h p W data n room
  obtain ⟨layout,sub,_,off⟩ := rawLayout W data.large data.parity
  let L := outer (raw W) (h-1) 1 1 (h-2) (h-2)
  have large := data.large
  have fits : Fits (h-1) 1 1 (h-2) (h-2) := by
    unfold Fits
    omega
  have cover : outline W ⊆ L := by
    intro z hz
    refine ⟨?_,?_⟩
    · obtain ⟨v,_,rfl⟩ := hz
      let s := owner W.d v
      obtain ⟨left,right,low,high,_⟩ := (wallPoints h).1 s
      refine ⟨(col s - 1)/2,row s - 1,Nat.zero_le _,by omega,Nat.zero_le _,by omega,v,?_,rfl⟩
      change s ∈ Rooms.cell h ((col s - 1)/2) (row s - 1)
      exact ⟨by omega,by omega,by omega⟩
    rintro ⟨i,j,hi,ih,hj,jh,cellHit⟩
    exact Set.disjoint_left.mp (off i j hi (by omega) hj (by omega)) cellHit hz
  refine ⟨L,fun _ hz ↦ data.inside (sub hz.1),?_,?_,data.wall.trans cover,
    outside layout fits⟩
  · rw [data.rim]
    exact Set.insert_subset_insert cover
  apply Set.disjoint_left.mpr
  rintro z hz ⟨i,j,_,hi,_,hj,x,y,xl,xr,yl,yr,hit⟩
  exact hz.2 ⟨x,y,by omega,by omega,by omega,by omega,hit⟩

end GroupOptimization.GeneralDeltaIP.LiftGrid
