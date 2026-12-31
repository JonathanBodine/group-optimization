import GeneralDeltaChallenges.TerraceTraverse
import GeneralDeltaIP.TerraceHigh.Results
import GeneralDeltaIP.TerraceNetwork.Results
import GeneralDeltaIP.TerraceMove.Results
import GeneralDeltaIP.TerraceBands.Results
import GeneralDeltaIP.TerraceLift.Results
import GeneralDeltaIP.TerraceCut.Results
import GeneralDeltaIP.TerraceWindow.Results
import GeneralDeltaIP.SceneryWindow.Results

/-! # From a thin strip of levels to a fan frontier -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Scenery
open scoped Classical

theorem moveAll : MoveAll := moveAllOf moveRows moveRoots movePaths

theorem traverseOf (clear : Terrace.Clear) : Traverse := by
  intro E V M _ _ n G S p H U f o t R i j w P c A B lv pos ij low wide hc thin
  have high := lv.net.grid.deep _ _ lv.net.grid.apex
  have win := (window G S H p U f o i j n lv.margin high pos low).1
  have move := moveStrip G S H f n i j c P low hc
  obtain ⟨net,margin⟩ := moveAll G S p H U f o t R c _ lv move (windowFix win hc).2.1
  obtain ⟨L,layers,count⟩ :=
    bands _ _ _ _ _ _ i j net.route net.rows pos ij (by omega)
  have strict := clear G S p H U f o t R i j P c lv pos low move
  have cut := thin _ _ _ _ L strict layers (wide.trans count.ge)
  apply atCut (reroute G c) S p A B P _ _ f o t R w net margin (by omega)
  refine liftCut _ _ _ _ _ _ i j w net.route pos ij ?_ cut
  rintro _ ⟨a,rfl⟩
  exact lt_of_lt_of_le (by omega : j < 3*n) (net.grid.deep _ _ (net.grid.tops a))

theorem fannedOf (traverse : Traverse) : Terrace.Fanned := by
  intro E V M _ _ n G S p H U f o t R s w lv room Q few
  obtain ⟨i,j,pos,ij,low,wide,off⟩ := clearBand G S f Q s n w few room
  have high := lv.net.grid.deep _ _ lv.net.grid.apex
  obtain ⟨win,apart,eq⟩ := window G S H p U f o i j n lv.margin high pos low
  refine ⟨_,_,win,apart,by rwa [eq],?_⟩
  intro P _ c
  exact traverse G S p H U f o t R i j w P c lv pos ij low wide

end GroupOptimization.GeneralDeltaIP.Terrace
