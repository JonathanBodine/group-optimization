import GeneralDeltaIP.PairPricing.Validate
import GeneralDeltaIP.StepCode.Calls

/-! # Testing the sum of the two returned words -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {A : ∀ i, Duo (J i).n}
  {I : ∀ i, Box (J i).n} {c x y : ∀ i, Fin (J i).n → ℤ}
  {u : ∀ i d, Fin ((A i).part d).h → ℤ} {j : ∀ i, Fin (J i).L.m}

theorem checkCode
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (word : Binary src (fun i ↦ .integerVector (x i))) :
    Binary src (fun i ↦ .bit (decide ((J i).T *ᵥ x i = (J i).f))) := by
  refine Binary.map arg.fst (arg.snd.fst.pair word) fun _ h ↦ ?_
  have a := h.fst.fst.matrixVecZ h.snd
  have b := h.fst.snd
  refine (b.len.all (R := fun i j ↦ ((J i).T *ᵥ x i) j = (J i).f j) ?_).iff
    (fun _ ↦ funext_iff.symm)
  exact fun _ l j ↦ (((a.pull l).entry j).eqQ ((b.pull l).entry j)).iff fun _ ↦ by norm_cast

theorem addCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (left : Binary src (fun i ↦ .integerVector (x i)))
    (right : Binary src (fun i ↦ .integerVector (y i))) :
    Binary src (fun i ↦ .integerVector (x i + y i)) := by
  refine Binary.map seed (left.pair right) fun _ h ↦ ?_
  exact h.fst.addHeights h.snd

theorem check
    (support : ∀ i, (A i).Supported) (read : ∀ i, Reads (J i) (A i) (u i))
    (space : ∀ i, rowSpace (J i).T = (A i).space)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (left : Binary src (fun i ↦ .integerVector (x i)))
    (right : Binary src (fun i ↦ .integerVector (y i)))
    (hx : ∀ i, Wins (request (J i) (A i) (u i) (j i) false) ((A i).box false (I i)) (c i) (x i))
    (hy : ∀ i, Wins (request (J i) (A i) (u i) (j i) true) ((A i).box true (I i)) (c i) (y i)) :
    Procedure src (fun i ↦ Offer (J i) (A i) (I i) (c i) (j i)) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  have ok := fun i ↦ (read i).validated (support i) (space i) (hx i) (hy i)
  have word := addCode (J := J) arg.fst left right
  refine Procedure.branch (checkCode arg word) ?_ ?_
  · exact ((yes.pair word).pull Subtype.val).result fun i ↦ (ok i.val).1 i.property
  exact ((no.pair no).pull Subtype.val).result fun i ↦ (ok i.val).2 i.property

end GroupOptimization.GeneralDeltaIP.Gain.Duo
