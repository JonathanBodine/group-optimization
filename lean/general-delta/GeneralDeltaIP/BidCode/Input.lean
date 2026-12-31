import GeneralDeltaIP.BidCode.Matrix

/-! # Compiling the right side and objective of the price LP -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
  {w c : ∀ i, Fin (n i) → ℤ} {P : ∀ i, Finset (Fin (n i))}
  {S : ∀ i, Fin (m i) → Finset (Fin (n i))}

theorem budgetCode (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i))) :
    SP E (fun i ↦ .rat (budget (w i))) := by
  change SP E (fun i ↦ .integerVector (w i)) at weights
  have magnitude : SP E (fun i ↦ .rats (fun j ↦ |(w i j : ℚ)|)) :=
    weights.len.vector fun _ l j ↦ ((weights.pull l).entry j).absQ
  exact magnitude.sumQArray.congr fun i ↦ by simp [budget]

theorem widthCode (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (pins : SP E (fun i ↦ (Numbering.fin (n i)).bits (P i))) :
    SP E (fun i ↦ .integerVector (width (P i) (budget (w i)))) := by
  have W := budgetCode weights
  have size : SP E (fun i ↦ .idx (n i)) := pins.len
  refine size.vector fun F l j ↦ ?_
  have test := Relax.CoreCode.memCode (pins.pull l) j
  refine (test.ite ((W.addQ W).pull l) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ P i.1 <;> simp [width,h,two_mul]

theorem rhsCode (c : ∀ i, Fin (n i) → ℤ)
    (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (pins : SP E (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (data : SP E (fun i ↦ Value.vec (m i) fun j ↦ (Numbering.fin (n i)).bits (S i j))) :
    SP E (fun i ↦ (rows (n i) (m i)).weights
      (model (w i) (budget (w i)) (P i) (c i) (S i)).b) := by
  have limits := widthCode weights pins
  refine rowTable (fun i r ↦ .rat ((model (w i) (budget (w i)) (P i) (c i) (S i)).b r))
    limits limits (data.len.vec fun _ l j ↦ ?_)
  have gain := profitCode (weights.pull l) ((data.pull l).get (i := fun i ↦ i.2) j)
  exact gain.negQ.congr fun i ↦ by simp [model]

theorem objectiveCode (coef : SP E (fun i ↦ (Numbering.fin (n i)).weights (c i))) :
    SP E (fun i ↦ (cols (n i)).weights (Sum.elim (c i) (fun _ ↦ -3))) := by
  refine colTable (n := n) (fun i j ↦ .rat (Sum.elim (c i) (fun _ : Unit ↦ -3) j : ℤ))
    coef ?_
  have one := Run.oneQ E
  exact ((one.addQ one).addQ one).negQ.congr fun _ ↦ by norm_num

theorem inputCode {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (pins : Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (coef : Binary src (fun i ↦ (Numbering.fin (n i)).weights (c i)))
    (data : Binary src (fun i ↦ Value.vec (m i) fun j ↦ (Numbering.fin (n i)).bits (S i j))) :
    Binary src (fun i ↦ ((model (w i) (budget (w i)) (P i) (c i) (S i)).reindex
      (rows (n i) (m i)).e (cols (n i)).e).input) := by
  have mat := Binary.map seed (pins.pair data) fun _ h ↦ matrixCode (S := S) h.fst.len h.snd
  have rhs := Binary.map seed (weights.pair (pins.pair data)) fun _ h ↦
    rhsCode c h.fst h.snd.fst h.snd.snd
  have objective := Binary.map seed coef fun _ h ↦ objectiveCode h
  exact seed.pair (mat.pair (rhs.pair objective))

end GroupOptimization.GeneralDeltaIP.Stable.Bid
