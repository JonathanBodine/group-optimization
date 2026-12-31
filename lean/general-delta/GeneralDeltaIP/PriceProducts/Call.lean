import GeneralDeltaIP.PriceProducts.Restrict
import GeneralDeltaIP.PairPricing.Call
import GeneralDeltaIP.DisplayRational.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.Product

open Finset Matrix GroupConstrainedIP Gain Gain.RaiseSheet Cap
open GroupSFM GroupSFM.Machine Certificates TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
  {J : Ω → Base} {X : ∀ i, Finset (Fin (J i).n)}
  {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}

private theorem restrictCode (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i))) :
    Binary src (fun i ↦ (restrictBase (J i) (X i)).input
      (restrictBox (X i) (I i)) (c i ∘ (X i).orderEmbOfFin rfl)) := by
  refine Binary.map arg.fst (arg.pair mask) fun E data ↦ ?_
  have a := data.fst
  have sel := data.snd
  have ids := sel.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  have mat : SP E (fun i ↦ .mat (overQ (J i).T)) := a.snd.fst.fst
  have pick {v : ∀ i, Fin (J i).n → Value} (vec : SP E (fun i ↦ .vec (J i).n (v i))) :
      SP E (fun i ↦ .vec (X i).card (v i ∘ (X i).orderEmbOfFin rfl)) := by
    refine sel.card.vec fun _ l j ↦ ?_
    have key := (ids.pull l).get (i := fun i ↦ i.2) j
    exact (vec.pull l).get (i := fun i ↦ (X i.1).orderEmbOfFin rfl i.2) key
  have lab := a.snd.snd.snd.fst
  have box := a.snd.snd.snd.snd
  have labels := lab.fst.both ((pick lab.snd.fst).both lab.snd.snd)
  have prices := ((pick box.fst.fst).both (pick box.fst.snd)).both (pick box.snd)
  exact a.fst.both (((mat.pickColumns ids).both a.snd.fst.snd).both
    (a.snd.snd.fst.both (labels.both prices)))

private theorem padSum {N : ℕ} (S : Finset (Fin N)) (y : Fin S.card → ℤ) (j : Fin N) :
    ((pad S y j : ℤ) : ℚ) = ∑ k, if S.orderEmbOfFin rfl k = j then (y k : ℚ) else 0 := by
  by_cases hj : j ∈ S
  · obtain ⟨a,rfl⟩ := (S.range_orderEmbOfFin rfl).ge hj
    simp [at_col]
  have away (k) : S.orderEmbOfFin rfl k ≠ j := fun e ↦ hj (e ▸ S.orderEmbOfFin_mem rfl k)
  simp [off y j hj,away]

private theorem padCode {S : ∀ i, Finset (Fin (n i))} {y : ∀ i, Fin (S i).card → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (mask : Binary src (fun i ↦ .mask (S i)))
    (value : Binary src (fun i ↦ .integerVector (y i))) :
    Binary src (fun i ↦ .integerVector (pad (S i) (y i))) := by
  refine Binary.map seed (mask.pair value) fun E h ↦ ?_
  have ids := h.fst.orderedIndices (r := fun i ↦ (S i).card) fun _ ↦ rfl
  refine h.fst.len.vector fun _ l j ↦ ?_
  simp only [padSum]
  refine (h.snd.len.pull l).sumQ fun F t k ↦ ?_
  have col := (ids.pull (t.trans l)).get (i := fun i ↦ i.2) k
  have val := (h.snd.pull (t.trans l)).entry k
  refine ((col.eqFin (j.pull t)).ite val (Run.zeroQ F)).congr fun _ ↦ ?_
  simp [apply_ite Value.rat]

theorem call {E : Encoding} {D g : ℕ} (solve : BasePricingAt E D g)
    (ok : ∀ i, (restrictBase (J i) (X i)).Ready E D g) (pin : ∀ i, pins (I i) (X i))
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i))) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  have req := restrictCode arg mask
  obtain ⟨q,d,e,run⟩ := solve
  have res := Procedure.pre ⟨q,d,e,fun i ↦ run _ (ok i) (restrictBox (X i) (I i))
    (c i ∘ (X i).orderEmbOfFin rfl)⟩ req
  refine StepCode.dispatch (Y := fun i ↦ Fin (X i).card → ℤ)
    (pack := fun _ ↦ Value.integerVector) res ?_ ?_
  · intro Ξ π y code good
    have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst true
    have word := padCode (S := fun i ↦ X (π i)) (y := y)
      (arg.fst.pull π) (mask.pull π) code
    exact ((yes.pull π).pair word).result fun i ↦
      .inr ⟨_,rfl,optimal_pad (J := J (π i)) (c := c (π i)) (pin (π i)) (good i)⟩
  intro Ξ π missing
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  exact ((no.pair no).pull π).result fun i ↦ .inl ⟨rfl,no_solution (pin _) (missing i)⟩

end GroupOptimization.GeneralDeltaIP.Terminals.Product
