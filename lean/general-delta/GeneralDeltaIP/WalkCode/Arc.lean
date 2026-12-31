import GeneralDeltaIP.WalkCode.Rows

/-! # Computing an active arc predicate on parity states -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
variable {u v : ∀ i, Node (Fin (n i))}

theorem side (b : Bool) : SP E (fun _ ↦ Numbering.binary.key b) :=
  Run.const E (Numbering.binary.e.symm b).val

theorem nodeKey {z : ∀ i, Fin (n i)} (zkey : SP E (fun i ↦ .idx (z i).val)) (b : Bool) :
    SP E (fun i ↦ (states (n i)).key (z i,b)) :=
  (Run.const E 2).packIndex zkey (side b)

theorem nodeParts (h : SP E (fun i ↦ .idx (n i))) (p : SP E (fun i ↦ (states (n i)).key (u i))) :
    SP E (fun i ↦ .idx (u i).1.val) ∧ SP E (fun i ↦ Numbering.binary.key (u i).2) := by
  have q : SP E (fun i ↦ .idx (Graphic.Grid.pack (u i).1 (Numbering.binary.e.symm (u i).2)).val) := p
  have two := Run.const E Numbering.binary.n
  exact ⟨(h.gridRow two q).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (n i)).val)
      (Graphic.Grid.row_pack (u i).1 (Numbering.binary.e.symm (u i).2)),
    (two.unpackVertex h q).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin Numbering.binary.n).val)
      (Graphic.Grid.col_pack (u i).1 (Numbering.binary.e.symm (u i).2))⟩

theorem arcCode
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide (arc (G i) (A i) (u i) (v i)))) := by
  obtain ⟨x,b⟩ := nodeParts graph.len p
  obtain ⟨y,c⟩ := nodeParts graph.len q
  have dif := (b.eqFin c).neg.iff (B := fun i ↦ (u i).2 ≠ (v i).2)
    fun i ↦ not_congr Numbering.binary.e.symm.injective.eq_iff
  exact ((Relax.CoreCode.memCode set x).conj ((Relax.CoreCode.memCode set y).conj
    (((graph.get x).get y).conj dif))).iff fun _ ↦ Iff.rfl

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
