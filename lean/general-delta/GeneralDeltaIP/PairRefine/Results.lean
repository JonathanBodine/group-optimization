import GeneralDeltaIP.PairRefine.Basic
import GeneralDeltaIP.PairPresent.Results
import GeneralDeltaIP.TerminalResult.Core

/-! # Distance to regularity from a pair join on two large shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Finset Matrix Module Binary Function Clique Relations
open scoped Classical

theorem refineJoin : RefineJoin := by
  intro E _ J S join
  obtain ⟨M,iM,A,f,big,ind,map,eq⟩ := presentJoin J S join
  obtain ⟨C,V,iC,iV,tag,B,h,refines,same,cells⟩ := Clique.triangle (shore S) A f big ind map
  exact ⟨C,V,iC,iV,tag,B,h,refines,eq.trans same,cells⟩

theorem joinCells : JoinCells := joinCells_of_refine refineJoin

theorem joinBound : JoinBound := joinBound_of_cells joinCells

end GroupOptimization.GeneralDeltaIP.Pair
