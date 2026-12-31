import GeneralDeltaChallenges.ForestCombine
import GeneralDeltaIP.ForestTerminal.Results
import GeneralDeltaIP.ForestRepresentative.Results
import GeneralDeltaIP.ForestRepair.Results
import GeneralDeltaIP.ForestResolve.Results
import GeneralDeltaIP.ForestJoin.Results
import GeneralDeltaIP.ForestNormalize.Results
import GeneralDeltaIP.ForestRead.Results

/-! # Correctness of merging the three charts on the retained labels -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift Binary
open scoped Classical

theorem merge : Merge := by
  intro N m d D P T w valid root ne L F common
  let C := w.chart T
  let K := D.terminals T P
  let Q := D.merge T P
  obtain ⟨B,cost,near⟩ := reference C L F common
  obtain ⟨bound,base,clean⟩ := terminals_ok T w valid root (control T C B cost)
  obtain ⟨sign,err⟩ := repaired T w K _ (representative_ok T K base) clean
  let x := Q.x ∘ (Subtype.val : P → Fin N)
  let y := Q.y ∘ (Subtype.val : P → Fin N)
  have rank := joint_bound C B cost K bound Q.r x y (fun e ↦ err e.val e.property)
  change Fixed T C.u C.v (incidence T C.u C.v x y) ∧
    distance L (rows (incidence T C.u C.v x y)) ≤ d + joinBound d
  constructor
  · apply (columns T C.u C.v (fun e ↦ ne e.val e.property) _).mpr
    exact ⟨x,y,fun e ↦ sign.2.1 e.val,fun e ↦ sign.2.2 e.val,rfl⟩
  rw [← normalize T C.u C.v Q.r x y valid sign.1]
  exact (distance_triangle L (rows B) _).trans
    (Nat.add_le_add near ((span_comparison (C.fresh Q.r x y) B).trans rank))

end GroupOptimization.GeneralDeltaIP.ForestCode
