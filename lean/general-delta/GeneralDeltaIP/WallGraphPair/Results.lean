import GeneralDeltaIP.WallGraphTile.Results
import GeneralDeltaIP.WallGraphArray.Results
import GeneralDeltaIP.WallGraphChain.Results
import GeneralDeltaIP.WallGraphCell.Results
import GeneralDeltaIP.WallGraphArrays.Results
import GeneralDeltaIP.WallGraphSelect.Find
import GeneralDeltaIP.WallGraphQuiet.Results
import GeneralDeltaIP.WallGraphDivide.Results

/-! # Two disjoint tests after a bounded deletion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem tiledClique : TiledClique := tiledClique_of_cells extendTile neighbors chain crissCross

theorem findTest : FindTest := findTest_of_array badTile tiledClique

theorem dividingPair : DividingPair := by
  intro p
  refine ⟨exteriorSize p,?_⟩
  intro r
  let g := 2*r+5
  obtain ⟨l,pack⟩ := twoArrays p g (spacing p) (by omega) (by omega)
  obtain ⟨h₀,clear⟩ := quiet p l
  refine ⟨h₀,?_⟩
  intro h big _ M V _ _ a b X _ miss W
  obtain ⟨D,t,small,left,room,safe⟩ := clear h big a b X miss W
  obtain ⟨w,x,y,layout,gap⟩ := pack h t left room
  choose i R good stays sub located using fun k ↦
    findTest a b X h g W D p _ t l w x (y k) miss safe room (layout k)
  refine ⟨D,g,R,small.le,by omega,by omega,by omega,?_,fun k ↦ ⟨sub k,stays k,good k⟩⟩
  apply Set.disjoint_left.mpr
  intro v first second
  obtain ⟨z,rfl⟩ := sub 0 first
  exact (not_lt_of_ge (located 0 z first).2)
    ((gap (i 0) (i 1)).trans (located 1 z second).1)

theorem twin : Twin := fromPair dividingPair

end GroupOptimization.GeneralDeltaIP.WallGraph
