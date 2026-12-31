import GeneralDeltaIP.WalkCode.Matrix
import GeneralDeltaIP.WalkOk.Results

/-! # Solving the compact pricing LP on the integer machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}

private theorem rhs (G : ∀ i, Graph (Fin (n i))) (A : ∀ i, Finset (Fin (n i)))
    (w : ∀ i, Fin (n i) → ℤ) (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ (rows (n i)).weights (model (G i) (A i) (w i)).b) := by
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ trips (n i))
    (fun i j ↦ .rat ((model (G i) (A i) (w i)).b j)) ?_ ?_
  · exact h.vec fun D _ _ ↦ ((Run.oneQ D).addQ (Run.oneQ D)).negQ.congr
      fun _ ↦ by simp [model,one_add_one_eq_two]
  exact (tripsCount h).vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [model]

private theorem objective (G : ∀ i, Graph (Fin (n i))) (A : ∀ i, Finset (Fin (n i)))
    (profit : SP E (fun i ↦ (vertices (n i)).weights (w i))) :
    SP E (fun i ↦ (columns (n i)).weights (model (G i) (A i) (w i)).c) := by
  have p : SP E (fun i ↦ .integerVector (w i)) := profit
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ places (n i))
    (fun i j ↦ .rat ((model (G i) (A i) (w i)).c j)) ?_ ?_
  · exact p.len.vec fun _ l j ↦ ((p.pull l).entry j).negQ.congr
      fun _ ↦ by simp [model,vertices,Numbering.fin]; rfl
  exact (placesCount p.len).vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [model]

theorem solve {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ (vertices (n i)).graph (G i)))
    (set : Binary src (fun i ↦ (vertices (n i)).bits (A i)))
    (weights : Binary src (fun i ↦ (vertices (n i)).weights (w i)))
    (sat : ∀ i, Supported (G i) (A i) (w i)) :
    ∃ Z : ∀ i, Solution (Fin (n i)), (∀ i, (model (G i) (A i) (w i)).Cert (Z i)) ∧
      Binary src (fun i ↦ (rows (n i)).weights (Z i).y) := by
  have ok := fun i ↦ validModel (G i) (A i) (w i) (sat i)
  have mat := Binary.map seed (graph.pair set) fun _ e ↦ constraints (G := G) (A := A) e.fst e.snd
  have b := Binary.map seed set fun _ e ↦ rhs G A w e.len
  have c := Binary.map seed weights fun _ e ↦ objective G A (w := w) e
  obtain ⟨Z,cert,data⟩ := NumberLP.solve (fun i ↦ rows (n i)) (fun i ↦ columns (n i))
    (fun i ↦ model (G i) (A i) (w i)) 2 (seed.pair (mat.pair (b.pair c)))
    (fun i ↦ (ok i).2) (fun i ↦ (ok i).1)
  exact ⟨Z,cert,data.snd.snd⟩

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
