import GeneralDeltaChallenges.Bid
import GeneralDeltaIP.CoreCode.Blocks
import GeneralDeltaIP.StableBranch.Results

/-! # Numbering the price LP and computing the guessed coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}

def rows (n m : ℕ) : Numbering (Row (Fin n) m) :=
  (Numbering.fin n).sum ((Numbering.fin n).sum (Numbering.fin m))

def single : Numbering Unit := ⟨1,finOneEquiv⟩

def cols (n : ℕ) : Numbering (Col (Fin n)) := (Numbering.fin n).sum single

theorem rowTable (f : ∀ i, Row (Fin (n i)) (m i) → Value)
    (top : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inl u)))
    (mid : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inr (.inl u))))
    (bot : SP E (fun i ↦ .vec (m i) fun j ↦ f i (.inr (.inr j)))) :
    SP E (fun i ↦ (rows (n i) (m i)).table (f i)) := by
  let L := fun i ↦ Numbering.fin (n i)
  let M := fun i ↦ Numbering.fin (m i)
  refine NumberLP.sumTable L (fun i ↦ (L i).sum (M i)) f top ?_
  exact NumberLP.sumTable L M (fun i a ↦ f i (.inr a)) mid bot

theorem colTable (f : ∀ i, Col (Fin (n i)) → Value)
    (left : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inl u)))
    (right : SP E (fun i ↦ f i (.inr ()))) :
    SP E (fun i ↦ (cols (n i)).table (f i)) := by
  refine NumberLP.sumTable (fun i ↦ Numbering.fin (n i)) (fun _ ↦ single) f left ?_
  exact (Run.one E).vec fun _ l _ ↦ right.pull l

theorem coeffCode {Y U : ∀ i, Finset (Fin (n i))}
    (y : SP E (fun i ↦ (Numbering.fin (n i)).bits (Y i)))
    (u : SP E (fun i ↦ (Numbering.fin (n i)).bits (U i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).weights (coeff (Y i) (U i))) := by
  change SP E (fun i ↦ .integerVector (coeff (Y i) (U i)))
  have size : SP E (fun i ↦ .idx (n i)) := y.len
  refine size.vector fun F l j ↦ ?_
  have a := Relax.CoreCode.memCode (y.pull l) j
  have b := Relax.CoreCode.memCode (u.pull l) j
  have two := (Run.oneQ F).addQ (Run.oneQ F)
  have three := two.addQ (Run.oneQ F)
  refine (b.ite (a.ite two (Run.oneQ F)) (a.ite three (Run.zeroQ F))).congr fun i ↦ ?_
  by_cases hu : i.2 ∈ U i.1 <;> by_cases hy : i.2 ∈ Y i.1 <;> norm_num [coeff,hu,hy]

end GroupOptimization.GeneralDeltaIP.Stable.Bid
