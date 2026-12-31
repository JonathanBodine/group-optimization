import GeneralDeltaIP.WalkCode.Difference

/-! # Generating step constraints on the two sheets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
variable {z : ∀ i, Fin (n i)} {u v : ∀ i, Node (Fin (n i))}

private theorem endpoints
    (h : SP E (fun i ↦ .idx (n i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ (vertices (n i)).table fun j ↦
      .rat ((-(unit (u i).1 j + unit (v i).1 j) : ℤ) : ℚ)) := by
  refine h.vec fun D l j ↦ ?_
  have x := Relax.CoreCode.unitCode ((nodeParts h p).1.pull l) j
  have y := Relax.CoreCode.unitCode ((nodeParts h q).1.pull l) j
  exact ((Run.zeroQ D).subQ (x.addQ y)).congr fun _ ↦ by simp [vertices,Numbering.fin]; rfl

theorem stepCode
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (hz : SP E (fun i ↦ .idx (z i).val))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ (columns (n i)).table fun j ↦ .rat (entries (G i) (A i) (.inr (z i,u i,v i)) j)) := by
  have gate := arcCode graph set p q
  have h : SP E (fun i ↦ .idx (n i)) := graph.len
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ places (n i))
    (fun i j ↦ .rat (entries (G i) (A i) (.inr (z i,u i,v i)) j)) ?_ ?_
  · have blank : SP E (fun i ↦ (vertices (n i)).table fun _ ↦ .rat 0) :=
      h.vec fun D _ _ ↦ Run.zeroQ D
    refine (gate.ite (endpoints h p q) blank).congr fun i ↦ ?_
    by_cases he : arc (G i) (A i) (u i) (v i) <;> simp [he, Numbering.table, entries]
  have blank : SP E (fun i ↦ (places (n i)).table fun _ ↦ .rat 0) :=
    (placesCount h).vec fun D _ _ ↦ Run.zeroQ D
  refine (gate.ite (differences h hz p q) blank).congr fun i ↦ ?_
  by_cases he : arc (G i) (A i) (u i) (v i) <;> simp [he, Numbering.table, entries]

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
