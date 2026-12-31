import GeneralDeltaIP.CoreCode.Blocks

/-! # Constructing the numbered stable-set constraints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax.CoreCode

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

private theorem pairRows {u v : ∀ i, Fin (n i)}
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (hu : SP E (fun i ↦ .idx (u i).val))
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .integerVector (entries (G i) (A i) (.inr (.inr (u i,v i))))) := by
  have size : SP E (fun i ↦ .idx (n i)) := bits.len
  refine size.vector fun F l k ↦ ?_
  have sum := (unitCode (hu.pull l) k).addQ (unitCode (hv.pull l) k)
  refine (((activeCode graph bits hu hv).pull l).ite sum (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases act : active (G i.1) (A i.1) (u i.1) (v i.1) <;> simp [entries, act]

private theorem constraints
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i))) :
    SP E (fun i ↦ (rows (n i)).table fun r ↦ .integerVector (entries (G i) (A i) r)) := by
  have size : SP E (fun i ↦ .idx (n i)) := bits.len
  refine rowTable _ size ?_ ?_ ?_
  · refine size.vec fun _ l u ↦ (size.pull l).vector fun _ r k ↦ ?_
    exact (unitCode (u.pull r) k).negQ.congr fun i ↦ by simp [entries]
  · refine size.vec fun _ l u ↦ (size.pull l).vector fun _ r k ↦ ?_
    exact unitCode (u.pull r) k
  · refine size.vec fun _ l u ↦ (size.pull l).vec fun _ r v ↦ ?_
    exact pairRows ((graph.pull l).pull r) ((bits.pull l).pull r) (u.pull r) v

private theorem bounds (w : ∀ i, Fin (n i) → ℤ) (G : ∀ i, Graph (Fin (n i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i))) :
    SP E (fun i ↦ (rows (n i)).table fun r ↦ .rat ((model (G i) (A i) (w i)).b r : ℚ)) := by
  have size : SP E (fun i ↦ .idx (n i)) := bits.len
  refine rowTable _ size ?_ ?_ ?_
  · exact size.vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp [model]
  · refine size.vec fun F l u ↦ ?_
    refine ((memCode (bits.pull l) u).ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
    by_cases hi : i.2 ∈ A i.1 <;> simp [model, hi]
  · exact size.vec fun _ l _ ↦ (size.pull l).vec fun F _ _ ↦
      (Run.oneQ F).congr fun _ ↦ by simp [model]

theorem input {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : Binary src (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i))) :
    Binary src (fun i ↦ ((model (G i) (A i) (w i)).reindex
      (rows (n i)).e (Numbering.fin (n i)).e).input) := by
  have mat := Binary.map seed (graph.pair bits) fun _ data ↦
    constraints (G := G) (A := A) data.fst data.snd
  have rhs := Binary.map seed bits fun _ b ↦ bounds w G b
  exact seed.pair (mat.pair (rhs.pair weights))

end GroupOptimization.GeneralDeltaIP.Stable.Relax.CoreCode
