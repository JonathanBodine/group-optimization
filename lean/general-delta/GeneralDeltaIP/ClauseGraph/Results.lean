import GeneralDeltaIP.ClauseGraph.Cells

/-! # Generating the full adjacency matrix from signed constraints -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open GroupSFM.Machine

theorem graphCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ (Numbering.fin (n i)).node.graph (C i).relation)) :
    SP E (fun i ↦ (points (n i)).graph (graph (C i))) := by
  have table := literalTable size
  refine table.len.vec fun D l j ↦ (table.len.pull l).vec fun F k t ↦ ?_
  have p := WalkLP.atKey (E := D) (fun i ↦ points (n i.1)) j
  have q := WalkLP.atKey (E := F) (fun i ↦ points (n i.1.1)) t
  have a := (table.pull l).get (i := fun i ↦ i.2) j
  have b := ((table.pull l).pull k).get (i := fun i ↦ i.2) t
  exact cellCode ((size.pull l).pull k) ((data.pull l).pull k) (p.pull k) q (a.pull k) b

end GroupOptimization.GeneralDeltaIP.Stable.Clause
