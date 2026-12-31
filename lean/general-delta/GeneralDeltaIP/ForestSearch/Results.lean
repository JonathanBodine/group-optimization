import GeneralDeltaIP.ForestSector.Results
import GeneralDeltaIP.ForestReached.Results

/-! # The common sector from bounded search -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

theorem buildSector : BuildSector := by
  intro N m _ a z A disj
  obtain ⟨R,cover,up,depth⟩ := reached a z (barrier A) (A 3) (last_disjoint disj)
  obtain ⟨T,good,part⟩ := sector_of_growth disj R
  rw [cover] at part
  have eq := good.2.1.trans depth
  rw [up,depth] at good
  refine ⟨T,good,fun v ↦ ?_,part⟩
  rw [eq]
  exact (card_filter_le _ _).trans_eq (by simp)

end GroupOptimization.GeneralDeltaIP.ForestCode
