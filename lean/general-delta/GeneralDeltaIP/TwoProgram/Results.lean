import GeneralDeltaIP.TwoWins.Results
import GeneralDeltaIP.TwoChoice.Results
import GeneralDeltaIP.TwoArrows.Results

/-! # A uniform algorithm for unary and pair constraints with two choices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TwoChoice

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable
open scoped Classical

theorem program : Program := by
  intro Ω E n H data
  have arcs := arrowsCode data
  have len := (data false false).len
  have ans : SP E (fun i ↦ bits (pick (H i))) := by
    refine len.vec fun _ l j ↦ ?_
    have side (b : Bool) := pastCode
      (H := fun i : Steps n ↦ H i.1) (x := fun i ↦ (i.2,b))
      (arcs.pull l) (WalkLP.nodeKey j b)
    exact winsCode (side true) (side false)
  refine ⟨ans, (len.all (R := fun i j ↦ ∀ k, ¬ H i (j,pick (H i) j) (k,pick (H i) k)) ?_).iff
    (fun i ↦ (correct (H i)).symm)⟩
  intro _ l j
  have x := (ans.pull l).get (i := fun i ↦ i.2) j
  refine (len.pull l).all (R := fun (i : Steps n) k ↦
    ¬ H i.1 (i.2,pick (H i.1) i.2) (k,pick (H i.1) k)) fun _ q k ↦ ?_
  have y := (ans.pull (q.trans l)).get (i := fun i ↦ i.2) k
  exact (cellCode (H := fun i ↦ H i.1.1) (j := fun i ↦ i.1.2) (k := fun i ↦ i.2)
    (fun a b ↦ (data a b).pull (q.trans l)) (j.pull q) k (x.pull q) y).neg

end GroupOptimization.GeneralDeltaIP.TwoChoice
