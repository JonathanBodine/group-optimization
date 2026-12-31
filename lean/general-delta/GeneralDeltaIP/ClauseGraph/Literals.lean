import GeneralDeltaChallenges.ClauseCode
import GeneralDeltaIP.WalkCode.Matrix

/-! # The literal carried by each point

The first block stores the true literal at each variable. In the
rectangular block the false literal is constant along each row.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {C : ∀ i, System (Fin (n i))}

theorem literalTable (size : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ (points (n i)).table fun u ↦ (Numbering.fin (n i)).node.key (literal u)) := by
  let L := fun i ↦ Numbering.fin (n i)
  let N := fun i ↦ (L i).node
  have count := WalkLP.statesCount size
  refine NumberLP.sumTable L (fun i ↦ (L i).prod (N i))
    (fun i u ↦ (N i).key (literal u)) ?_ ?_
  · exact size.vec fun _ _ j ↦ WalkLP.nodeKey j true
  refine NumberLP.prodTable L N (fun i u ↦ (N i).key (literal (.inr u))) count ?_
  exact size.vec fun _ l j ↦ (count.pull l).vec fun _ r _ ↦ WalkLP.nodeKey (j.pull r) false

theorem activeCode (size : SP E (fun i ↦ .idx (n i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).node.bits (allowed (C i)))) :
    SP E (fun i ↦ (points (n i)).bits (active (C i))) := by
  have table := literalTable size
  refine table.len.vec fun _ l j ↦ ?_
  have k := (table.pull l).get (i := fun i ↦ i.2) j
  refine ((bits.pull l).get (i := fun i ↦ (Numbering.fin (n i.1)).node.e.symm
    (literal ((points (n i.1)).e i.2))) k).congr fun i ↦ ?_
  simp [allowed, active]

end GroupOptimization.GeneralDeltaIP.Stable.Clause
