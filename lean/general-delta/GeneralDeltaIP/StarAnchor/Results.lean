import GeneralDeltaIP.StarAnchor.Assemble
import GeneralDeltaIP.StarGroups.Results
import GeneralDeltaIP.StarTransfer.Results

/-! # Every clean star passes the deterministic sign test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

theorem liftPieces : LiftPieces := by
  intro E V _ a z v L good
  let W := sectionSpace L (star a z v)
  have piece (e) : (fun f ↦ if twin (modTwo W) e f then (1 : ZMod 2) else 0) ∈ modTwo W := by
    unfold W
    rw [good.2]
    exact groups a z v e
  have full (e) : ∃ x ∈ modTwo W, x e ≠ 0 := by
    refine ⟨_,piece e,?_⟩
    simp [twin]
  have eq := transfer W good.1.le full
  intro e
  obtain ⟨x,hx,unit⟩ := SignLift.unitLift W good.1.le _ (piece e)
  refine ⟨x,hx,fun f ↦ ?_⟩
  change if related W e f then x f = 1 ∨ x f = -1 else x f = 0
  by_cases h : related W e f <;> simpa [eq e f,h] using unit f

theorem recover : Recover := by
  intro E V _ _ a z v L good
  exact assemble _ (liftPieces a z v L good)

end GroupOptimization.GeneralDeltaIP.StarCode
