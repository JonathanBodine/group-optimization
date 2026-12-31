import GeneralDeltaIP.WallGraphEscaping.Results
import GeneralDeltaIP.WallGraphCarry.Results
import GeneralDeltaIP.WallGraphStraight.Results
import GeneralDeltaIP.WallGraphTurned.Results
import GeneralDeltaIP.WallGraphRays.Results
import GeneralDeltaIP.WallGraphCrossed.Results
import GeneralDeltaIP.WallGraphGround.Results
import GeneralDeltaIP.WallGraphConfine.Results

/-! # A test that fails either condition gives a tile crossing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem barriers : Barriers := barriers_of_cases straight turned

theorem escaping : Escaping := escaping_of_barriers barriers carryAcross

theorem crossed : Crossed := crossed_of_rays rays

theorem badTile : BadTile := by
  intro M V a b X h g W R B D d x y w i j fit placed safe sub bad
  by_cases sep : Divides W R D
  · have clear := safe.1.mono_left sub
    have base := ground a b X g R D fit.high fit.odd clear
    have confined := confine a b X h g W R D base placed.sub placed.stays sep
    exact crossed a b X h g W R D d x y w i j fit placed base confined
      (by_contra fun no ↦ bad ⟨clear,sep,no⟩)
  exact escaping a b X h g W R B D d x y w i j fit placed safe sub sep

end GroupOptimization.GeneralDeltaIP.WallGraph
