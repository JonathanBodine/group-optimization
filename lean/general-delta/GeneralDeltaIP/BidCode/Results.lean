import GeneralDeltaIP.BidCode.Input
import GeneralDeltaIP.WalkCode.Traffic

/-! # A certified price LP call and the adjusted weights

Only the primal numerators and their common positive scale are
needed to form the adjusted integer objective.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {n m : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}

theorem adjustCode {E : Env Ω} {Z : ∀ i, Solution (Fin (n i)) (m i)}
    (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (primal : SP E (fun i ↦ .pair (.rat (Z i).p) ((cols (n i)).weights (Z i).x))) :
    SP E (fun i ↦ (Numbering.fin (n i)).weights (adjust (w i) (Z i))) := by
  change SP E (fun i ↦ .integerVector (w i)) at weights
  change SP E (fun i ↦ .integerVector (adjust (w i) (Z i)))
  refine weights.len.vector fun _ l j ↦ ?_
  have scaled := (primal.fst.pull l).mulQ ((weights.pull l).entry j)
  have delta := WalkLP.atWeight (fun i : Steps n ↦ cols (n i.1))
    (c := fun i ↦ (Z i.1).x) (x := fun i ↦ .inl i.2) (primal.snd.pull l) j
  exact (scaled.addQ delta).congr fun _ ↦ by simp [adjust,shift]

theorem bidCode (prog : PriceProgram) (bound : PriceBound) {src : Ω → Value}
    {c : ∀ i, Fin (n i) → ℤ} {P : ∀ i, Finset (Fin (n i))}
    {S : ∀ i, Fin (m i) → Finset (Fin (n i))}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (pins : Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (coef : Binary src (fun i ↦ (Numbering.fin (n i)).weights (c i)))
    (data : Binary src (fun i ↦ Value.vec (m i) fun j ↦ (Numbering.fin (n i)).bits (S i j)))
    (pos : ∀ i, 0 < m i) :
    ∃ Z : ∀ i, Solution (Fin (n i)) (m i),
      (∀ i, Bound (w i) (budget (w i)) (P i) (c i) (S i) (Z i)) ∧
      Binary src (fun i ↦ (Numbering.fin (n i)).weights (adjust (w i) (Z i))) := by
  have valid := fun i ↦ prog (w i) (budget (w i)) (P i) (c i) (S i)
    (sum_nonneg fun _ _ ↦ abs_nonneg _) (pos i)
  obtain ⟨Z,cert,code⟩ := NumberLP.solve (fun i ↦ rows (n i) (m i)) (fun i ↦ cols (n i))
    (fun i ↦ model (w i) (budget (w i)) (P i) (c i) (S i)) 1
    (inputCode seed weights pins coef data) (fun i ↦ (valid i).2) (fun i ↦ (valid i).1)
  refine ⟨Z,fun i ↦ bound _ _ _ _ _ _ (cert i),?_⟩
  exact Binary.map seed (weights.pair code.fst) fun _ h ↦ adjustCode (Z := Z) h.fst h.snd

end GroupOptimization.GeneralDeltaIP.Stable.Bid
