import GeneralDeltaIP.WalkCode.Step

/-! # The complete coefficient matrix on the double cover -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}

theorem atKey {V : Ω → Type} (L : ∀ i, Numbering (V i)) {j : ∀ i, Fin (L i).n}
    (h : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (L i).key ((L i).e (j i))) :=
  h.congr fun _ ↦ by simp only [Numbering.key, Equiv.symm_apply_apply]

theorem constraints
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i))) :
    SP E (fun i ↦ (rows (n i)).table fun r ↦ (columns (n i)).table fun j ↦
        .rat (entries (G i) (A i) r j)) := by
  have h : SP E (fun i ↦ .idx (n i)) := graph.len
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ trips (n i))
    (fun i r ↦ (columns (n i)).table fun j ↦ .rat (entries (G i) (A i) r j)) ?_ ?_
  · exact h.vec fun D l z ↦ rootCode (E := D) (G := fun i ↦ G i.1) (A := fun i ↦ A i.1) (h.pull l) z
  have m := statesCount h
  refine NumberLP.prodTable (fun i ↦ vertices (n i))
    (fun i ↦ (states (n i)).prod (states (n i)))
    (fun i t ↦ (columns (n i)).table fun j ↦ .rat (entries (G i) (A i) (.inr t) j))
    (m.mul m) (h.vec fun D l z ↦ ?_)
  refine NumberLP.prodTable (E := D) (fun i ↦ states (n i.1)) (fun i ↦ states (n i.1))
    (fun i t ↦ (columns (n i.1)).table fun j ↦ .rat (entries (G i.1) (A i.1) (.inr (i.2,t)) j))
    (m.pull l) ((m.pull l).vec fun F r u ↦ ((m.pull l).pull r).vec fun U k v ↦ ?_)
  have p := atKey (E := F) (fun i ↦ states (n i.1.1)) u
  have q := atKey (E := U) (fun i ↦ states (n i.1.1.1)) v
  exact stepCode (((graph.pull l).pull r).pull k) (((set.pull l).pull r).pull k)
    ((z.pull r).pull k) (p.pull k) q

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
