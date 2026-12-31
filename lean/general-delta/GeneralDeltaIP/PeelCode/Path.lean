import GeneralDeltaChallenges.PeelFlow
import GeneralDeltaIP.ReachCode.Results
import GeneralDeltaIP.WalkCode.Arc

/-! # Pruning the positive support between the two parity copies -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {z : ∀ i, Fin (n i)}
    {f : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → ℤ}

theorem pathCode (first : SP E (fun i ↦ .idx (z i).val))
    (loads : SP E (fun i ↦ (Numbering.fin (n i)).node.loads (f i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).node.edges (path (Numbering.fin (n i)) (z i) (f i))) := by
  refine Numbering.routeCode (L := fun i ↦ (Numbering.fin (n i)).node)
    (D := fun i ↦ live (f i)) (s := fun i ↦ (z i,false)) (t := fun i ↦ (z i,true))
    ?_ (WalkLP.nodeKey first false) (WalkLP.nodeKey first true)
  unfold Numbering.edges Numbering.table
  refine loads.len.vec fun _ l u ↦ (loads.len.pull l).vec fun F r v ↦ ?_
  have row := (loads.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)
  have entry := row.get (i := fun i ↦ i.2) v
  exact ((Run.zeroQ F).ltQ entry).congr fun _ ↦ by simp [live]

end GroupOptimization.GeneralDeltaIP.Stable.Peel
