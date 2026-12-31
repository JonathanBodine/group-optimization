import GeneralDeltaIP.WalkCode.Input

/-! # Decoding individual commodities from a dual solution -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
variable {Z : ∀ i, Solution (Fin (n i))} {z : ∀ i, Fin (n i)}
    {u v : ∀ i, Node (Fin (n i))}

theorem atWeight {I : Ω → Type} (L : ∀ i, Numbering (I i))
    {c : ∀ i, I i → ℤ} {x : ∀ i, I i}
    (data : SP E (fun i ↦ (L i).weights (c i))) (key : SP E (fun i ↦ (L i).key (x i))) :
    SP E (fun i ↦ .rat (c i (x i))) :=
  (data.entry (j := fun i ↦ (L i).e.symm (x i)) key).congr
    fun i ↦ by simp only [Equiv.apply_symm_apply]

theorem amountCode (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ .rat (amount (Z i) (z i))) :=
  atWeight (fun i ↦ rows (n i)) (c := fun i ↦ (Z i).y) (x := fun i ↦ .inl (z i)) data hz

theorem tripCode
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .rat (traffic (G i) (A i) (Z i) (z i) (u i) (v i))) := by
  have h : SP E (fun i ↦ .idx (n i)) := graph.len
  have m := statesCount h
  have step := h.add ((m.mul m).packIndex hz (m.packIndex p q))
  have term := atWeight (fun i ↦ rows (n i)) (c := fun i ↦ (Z i).y)
    (x := fun i ↦ .inr (z i,u i,v i)) data step
  refine ((arcCode graph set p q).ite term (Run.zeroQ E)).congr fun i ↦ ?_
  by_cases e : arc (G i) (A i) (u i) (v i) <;> simp [traffic,e]

theorem routeData
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ .pair (.rat (amount (Z i) (z i)))
      ((states (n i)).loads (traffic (G i) (A i) (Z i) (z i)))) := by
  have m := statesCount (n := n) graph.len
  refine (amountCode (Z := Z) data hz).both (Q := fun _ _ ↦ True) ?_
  refine m.vec fun F l a ↦ (m.pull l).vector fun U r b ↦ ?_
  have ap := atKey (E := F) (fun i ↦ states (n i.1)) a
  have bp := atKey (E := U) (fun i ↦ states (n i.1.1)) b
  exact tripCode (E := U) (Z := fun i ↦ Z i.1.1) ((graph.pull l).pull r)
    ((set.pull l).pull r) ((data.pull l).pull r) ((hz.pull l).pull r) (ap.pull r) bp

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
