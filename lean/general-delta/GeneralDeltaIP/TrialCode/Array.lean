import GeneralDeltaIP.TrialCode.Single

/-! # Flattening the rectangular trial table in the declared order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Scan

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin WalkLP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {Z : ∀ i, Solution (Fin (n i))}

private theorem startBits :
    SP E (fun _ ↦ Numbering.binary.table Value.bit) := by
  refine (Run.const E Numbering.binary.n).vec fun F _ j ↦ ?_
  refine (j.eqFin (side true)).congr fun i ↦ ?_
  apply congrArg Value.bit
  simp [Equiv.eq_symm_apply]

private theorem candidates (K : ℕ) {z : ∀ i, Fin (n i)}
    {j : ∀ i, Fin (iterations (vertices (n i))).n}
    (cert : ∀ i, (model (G i) (A i) (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ ((guesses (vertices (n i)) K).prod Numbering.binary).table fun a ↦
      (trial (vertices (n i)) (G i) (A i) (Z i) K (z i) (j i) a.1 a.2).encode
        (vertices (n i))) := by
  have bits := startBits (E := E)
  have m := statesCount (n := n) graph.len
  have count : SP E (fun i ↦ .idx (guesses (vertices (n i)) K).n) :=
    smallCount K (m.mul m)
  refine NumberLP.prodTable (fun i ↦ guesses (vertices (n i)) K) (fun _ ↦ Numbering.binary)
    _ bits.len ?_
  refine count.vec fun _ l q ↦ (bits.len.pull l).vec fun F r b ↦ ?_
  have bit := (bits.pull (r.trans l)).get (i := fun i ↦ i.2) b
  exact trialCode (E := F) K (fun i ↦ cert i.1.1) (graph.pull (r.trans l))
    (set.pull (r.trans l)) (data.pull (r.trans l)) (hz.pull (r.trans l))
    (hj.pull (r.trans l)) (q.pull r) bit

private theorem iterationsCode (K : ℕ) {z : ∀ i, Fin (n i)}
    (cert : ∀ i, (model (G i) (A i) (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ ((iterations (vertices (n i))).prod
      ((guesses (vertices (n i)) K).prod Numbering.binary)).table fun a ↦
      (trial (vertices (n i)) (G i) (A i) (Z i) K (z i) a.1 a.2.1 a.2.2).encode
        (vertices (n i))) := by
  have m := statesCount (n := n) graph.len
  have count : SP E (fun i ↦ .idx (iterations (vertices (n i))).n) := m.mul m
  refine NumberLP.prodTable (fun i ↦ iterations (vertices (n i)))
    (fun i ↦ (guesses (vertices (n i)) K).prod Numbering.binary) _
    ((smallCount K count).mul (Run.const E 2)) ?_
  refine count.vec fun F l j ↦ ?_
  exact candidates (E := F) K (fun i ↦ cert i.1) (graph.pull l) (set.pull l)
    (data.pull l) (hz.pull l) j

theorem arrayCode (K : ℕ)
    (cert : ∀ i, (model (G i) (A i) (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y)) :
    SP E (fun i ↦ offers (Numbering.fin (n i))
      (array (Numbering.fin (n i)) (G i) (A i) (Z i) K)) := by
  have size : SP E (fun i ↦ .idx (n i)) := graph.len
  have m := statesCount size
  have count := m.mul m
  refine NumberLP.prodTable (fun i ↦ vertices (n i))
    (fun i ↦ (iterations (vertices (n i))).prod
      ((guesses (vertices (n i)) K).prod Numbering.binary))
    (fun i a ↦ (trial (vertices (n i)) (G i) (A i) (Z i) K a.1 a.2.1 a.2.2.1 a.2.2.2).encode
      (vertices (n i))) (count.mul ((smallCount K count).mul (Run.const E 2))) ?_
  refine size.vec fun F l z ↦ ?_
  exact iterationsCode (E := F) K (fun i ↦ cert i.1) (graph.pull l) (set.pull l)
    (data.pull l) z

end GroupOptimization.GeneralDeltaIP.Stable.Scan
